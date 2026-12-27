"""Re-run all three public modes on the same pinned inputs in separate interpreters."""
from pathlib import Path
import json, subprocess, sys
from check_first import forward
from enumerate72 import Fiber, binary_pair, compressed, indices
from verify72 import graph_decode

def invoke(H, mode):
    cli = [sys.executable, '-B', str(Path(__file__).with_name('enumerate72.py')), mode]
    r = subprocess.run(cli, input=json.dumps(binary_pair(H)), text=True, capture_output=True, check=True)
    assert not r.stderr
    return r.stdout.splitlines()

def run(H, expected):
    d = len(H)
    what = ('empty', 'unique', 'multiple')[min(2, len(expected))]
    assert invoke(H, 'decide') == [what]
    rows = invoke(H, 'list')
    assert [json.loads(s) for s in rows] == [binary_pair(p) for p in expected]
    data, = invoke(H, 'graph')
    g = Fiber(H)
    obj = json.loads(data)
    assert obj == compressed(g)
    assert int(obj['d'], 2) == d and int(obj['period'], 2) == 2*d
    for a,b in expected:
        assert forward(a,b) == H
        shift = b[-1] // (2*d) * (2*d)
        rep = (tuple(x+shift for x in a),tuple(x-shift for x in b))
        assert graph_decode(obj, indices(g,rep)) == rep
    print(binary_pair(H), what, 'outputs', len(rows), 'edges', len(obj['edges']))
    for s in rows:
        print(s)

if __name__ == '__main__':
    run(((3,2),(2,1)), [((i,0),(4-i,0)) for i in range(1,4)])
    run(((6,2),(2,1)), [])
    run(((1,),), [((0,),(0,))])
    run(((5,),), [((i,),(4-i,)) for i in (3,1,4,2,0)])
    print('CLI PASS')
