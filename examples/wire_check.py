"""Compare both encoders and exercise the CLI decoders on the original four controls only."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json, subprocess, sys
from wire72 import Archive
from enumerate72 import binary_pair
from fold72 import Fiber

def call(script, mode, data):
    p = subprocess.run([sys.executable,'-B',str(Path(__file__).with_name(script)),mode],
                       input=data, text=True, capture_output=True, check=True)
    assert not p.stderr
    return p.stdout

def edges(g):
    return Counter((u,v) for u,v,_ in g.edges)

if __name__ == '__main__':
    root = Path(__file__).parent
    vectors = [json.loads(line) for line in (root/'wire.bits').read_text().splitlines()]
    for H, bs in zip([((3,2),(2,1)),((6,2),(2,1)),((1,),),((5,),)],vectors,strict=True):
        doc = json.dumps(binary_pair(H))
        assert call('wire72.py','pack',doc) == bs
        archive = Archive(bs)
        assert not hasattr(archive, 'H')
        direct = Fiber(H)
        assert archive.dom == direct.dom and archive.chains == direct.chains
        assert edges(archive) == edges(direct)
        for mode in ('decide','list'):
            result = call('wire72.py',mode,bs)
            assert result == call('enumerate72.py',mode,doc)
            if mode == 'decide':
                status = result.strip()
        print('H',H,'logicalBits',len(bs),'ascii_sha256',sha256(bs.encode()).hexdigest(),
              'decision',status,'items',len(result.splitlines()))
    print('WIRE PASS')
