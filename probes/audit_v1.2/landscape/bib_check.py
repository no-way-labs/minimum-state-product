#!/usr/bin/env python3
"""Bibliographic check for paper/references.bib (v1.2 audit, related work).

For each DOI below the script fetches the Crossref record and prints the
authors, title, venue, year, volume, issue, pages and record type, and the
abstract when Crossref holds one.  It then runs title searches (to confirm
that a DOI is the record of the intended publication), reads one DataCite
record (LIPIcs DOIs are registered there), one HAL title search and two
arXiv records.  A request that fails is repeated in up to four rounds.
Standard library only.  Needs network access to api.crossref.org,
api.datacite.org, api.archives-ouvertes.fr and export.arxiv.org.

Usage:  python3 probes/audit_v1.2/landscape/bib_check.py > probes/audit_v1.2/landscape/bib_check.out
"""
import json
import re
import time
import urllib.parse
import urllib.request

UA = {'User-Agent': 'bib-check/1.0 (python-urllib)'}
ROUNDS = 4

# (bib key, DOI)
DOIS = [
    ('Dijkstra1974', '10.1145/361179.361202'),
    ('Dijkstra1986', '10.1007/BF01843566'),
    ('Tchuente1981', '10.1051/ita/1981150100471'),
    ('BurnsPachl1989', '10.1145/63264.63403'),
    ('Ghosh1993', '10.1145/155183.155228'),
    ('GoudaHaddix1996', '10.1006/jpdc.1996.0066'),
    ('BlinLeBouderPetit2024', '10.1007/978-3-031-60603-8_6'),
    ('KlinkhamerEbnenasir2013', '10.1007/978-3-642-40213-5_2'),
    ('KlinkhamerEbnenasir2014', '10.1007/978-3-319-11764-5_18'),
    ('KlinkhamerEbnenasir2016', '10.1109/TPDS.2016.2536023'),
    ('Hoffman1960', '10.1090/psapm/010/0114759'),
    ('Mathlib2020', '10.1145/3372885.3373824'),
    ('QadeerShankar1998', '10.1007/978-0-387-35358-6_27'),
    ('AltisenCorbineauDevismes2016', '10.1007/978-3-319-39570-8_3'),
    ('AltisenCorbineauDevismes2017', '10.23638/LMCS-13(4:14)2017'),
    ('AltisenCorbineauDevismes2021', '10.1145/3427796.3427832'),
    ('AltisenCorbineauDevismes2023', '10.1016/j.tcs.2022.11.019'),
]

# title searches (Crossref query.bibliographic)
QUERIES = [
    'Qadeer Shankar Verifying a self-stabilizing mutual exclusion algorithm PROCOMET',
    'Chernoy Shalom Zaks On the performance of Beauquier and Debas self-stabilizing algorithm for mutual exclusion',
    'The Lean mathematical library mathlib Community CPP 2020',
]

DATACITE = [('AltisenCorbineauDevismes2023disc', '10.4230/LIPIcs.DISC.2023.2')]
HAL_TITLES = ['Certification of an Exact Worst-Case Self-Stabilization Time']
ARXIV = ['cs/9909013', '1610.08685']


def get(url):
    time.sleep(1.5)
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=45) as r:
        return r.read().decode('utf-8', 'replace')


def in_rounds(items, fetch):
    """fetch(item) for every item; items that raise are tried again, up to ROUNDS rounds."""
    done = {}
    err = {}
    pending = list(items)
    for rnd in range(ROUNDS):
        failed = []
        for it in pending:
            try:
                done[it] = fetch(it)
            except Exception as e:  # noqa: BLE001
                err[it] = repr(e)
                failed.append(it)
        pending = failed
        if not pending:
            break
        time.sleep(6 + 6 * rnd)
    return done, {it: err[it] for it in pending}


def clean(s, limit):
    return ' '.join(re.sub(r'<[^>]+>', ' ', s).split())[:limit]


def show(m, indent='  '):
    au = '; '.join((a.get('given', '') + ' ' + a.get('family', a.get('name', ''))).strip()
                   for a in m.get('author', []))
    yr = (m.get('issued', {}).get('date-parts') or [[None]])[0][0]
    print(indent + 'type      :', m.get('type'))
    print(indent + 'authors   :', au)
    print(indent + 'title     :', ' | '.join(m.get('title', [])))
    print(indent + 'container :', ' | '.join(m.get('container-title', [])))
    print(indent + 'year      :', yr, ' volume:', m.get('volume'), ' issue:', m.get('issue'),
          ' pages:', m.get('page'))
    print(indent + 'publisher :', m.get('publisher'), ' DOI:', m.get('DOI'))
    if m.get('abstract'):
        print(indent + 'abstract  :', clean(m['abstract'], 1000))


done, failed = in_rounds(DOIS, lambda kd: json.loads(
    get('https://api.crossref.org/works/' + urllib.parse.quote(kd[1], safe='/')))['message'])
for kd in DOIS:
    print('== %s  doi:%s' % kd)
    if kd in done:
        show(done[kd])
    else:
        print('  FETCH FAILED in %d rounds: %s' % (ROUNDS, failed[kd]))

done, failed = in_rounds(QUERIES, lambda q: json.loads(get(
    'https://api.crossref.org/works?rows=2&query.bibliographic=' + urllib.parse.quote(q)))['message']['items'])
for q in QUERIES:
    print('?? crossref query:', q)
    if q not in done:
        print('  QUERY FAILED in %d rounds: %s' % (ROUNDS, failed[q]))
        continue
    for m in done[q]:
        yr = (m.get('issued', {}).get('date-parts') or [[None]])[0][0]
        print('    %s | %s | %s | %s | vol. %s | pp. %s | %s' % (
            ', '.join(a.get('family', a.get('name', '')) for a in m.get('author', [])),
            ' '.join(m.get('title', [])), ' / '.join(m.get('container-title', [])), yr,
            m.get('volume'), m.get('page'), m.get('DOI')))
        if m.get('abstract'):
            print('      abstract:', clean(m['abstract'], 1000))

for key, doi in DATACITE:
    print('== %s  doi:%s (DataCite)' % (key, doi))
    try:
        a = json.loads(get('https://api.datacite.org/dois/' + urllib.parse.quote(doi, safe='/')))['data']['attributes']
        c = a.get('container') or {}
        print('  creators  :', '; '.join(x.get('name', '') for x in a.get('creators', [])))
        print('  title     :', ' | '.join(t.get('title', '') for t in a.get('titles', [])))
        print('  container :', c.get('title'), ' year:', a.get('publicationYear'), ' publisher:', a.get('publisher'))
        print('  pages     :', c.get('firstPage'), '-', c.get('lastPage'), ' volume:', c.get('volume'))
        for d in a.get('descriptions', [])[:1]:
            print('  abstract  :', clean(d.get('description', ''), 1000))
    except Exception as e:  # noqa: BLE001
        print('  FETCH FAILED:', repr(e))

print('== HAL records (title search, api.archives-ouvertes.fr)')
for t in HAL_TITLES:
    try:
        url = ('https://api.archives-ouvertes.fr/search/?wt=json&rows=3'
               '&fl=title_s,authFullName_s,abstract_s,journalTitle_s,conferenceTitle_s,producedDateY_i,docType_s'
               '&q=title_t:' + urllib.parse.quote('"' + t + '"'))
        for d in json.loads(get(url))['response']['docs']:
            print('  %s | %s | %s | %s | %s' % (
                '; '.join(d.get('authFullName_s', [])), ' '.join(d.get('title_s', [])),
                d.get('journalTitle_s') or d.get('conferenceTitle_s'), d.get('producedDateY_i'), d.get('docType_s')))
            for ab in d.get('abstract_s', [])[:1]:
                print('    abstract:', clean(ab, 1000))
    except Exception as e:  # noqa: BLE001
        print('  FETCH FAILED:', repr(e))

print('== arXiv records', ARXIV)
try:
    xml = get('http://export.arxiv.org/api/query?id_list=' + ','.join(ARXIV))
    for entry in re.findall(r'<entry>(.*?)</entry>', xml, flags=re.S):
        tid = re.search(r'<id>(.*?)</id>', entry, flags=re.S).group(1)
        title = clean(re.search(r'<title>(.*?)</title>', entry, flags=re.S).group(1), 300)
        names = re.findall(r'<name>(.*?)</name>', entry, flags=re.S)
        pub = re.search(r'<published>(.*?)</published>', entry, flags=re.S).group(1)
        summ = clean(re.search(r'<summary>(.*?)</summary>', entry, flags=re.S).group(1), 1000)
        print('  %s | %s | %s | published %s' % (tid, '; '.join(names), title, pub))
        print('    abstract:', summ)
except Exception as e:  # noqa: BLE001
    print('  FETCH FAILED:', repr(e))
