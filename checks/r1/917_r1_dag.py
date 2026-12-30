"""Check the structure of the exploratory dependency graph."""
import csv
from graphlib import TopologicalSorter
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    path = Path(__file__).with_name('dependencies.tsv')
    graph, status = {}, {}
    strength = ['failed', 'retired', 'unchecked', 'checked', 'reviewed', 'lean']
    with path.open(encoding='utf-8', newline='') as stream:
        rows = csv.DictReader(stream, delimiter='\t')
        require(rows.fieldnames == 'id claim status depends_on'.split(), 'header')
        for row in rows:
            require(None not in row and all(row.values()), 'invalid row')
            key = row['id']
            require(key.isalpha() and key not in graph, 'duplicate or invalid id')
            state, _, detail = row['status'].partition(':')
            require(state in strength and (state in ('checked', 'failed')) == bool(detail), key)
            status[key] = strength.index(state)
            deps = row['depends_on']
            graph[key] = [] if deps == '-' else deps.split(',')
            require(all(graph[key]) and len(set(graph[key])) == len(graph[key]), 'premise syntax')
    require(set(graph) == set('L H N J D Y M C P B G F Q Z U T X V'.split()), 'nodes')
    require(all(set(ds) <= graph.keys() for ds in graph.values()), 'missing premise')
    closure = {}
    for key in TopologicalSorter(graph).static_order():
        nodes = {key}.union(*(closure[dep] for dep in graph[key]))
        closure[key] = nodes
        weak = min(status[x] for x in nodes)
        ties = sorted(x for x in nodes if status[x] == weak)
        print(key, strength[weak], ','.join(ties), 'below reviewed',
              sum(status[x] < strength.index('reviewed') for x in nodes))
    for root in 'TJX':
        require(not closure[root].intersection('DYV'), 'failed or finite premise')
    require({'Z', 'Q', 'L'} <= closure['T'] and 'H' in closure['J'], 'missing structural step')
    print('PASS DAG only')


if __name__ == '__main__':
    main()
