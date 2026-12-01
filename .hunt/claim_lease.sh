#!/usr/bin/env bash
set -euo pipefail
SITE="${OMA_SITE:-https://lefttosolve.com}"
ID="${1:?usage: claim_lease.sh <problem-id> [force]}"
FORCE="${2:-}"
enc() { python3 -I -c 'import sys,urllib.parse;print(urllib.parse.quote(sys.argv[1],safe=""))' "$1"; }
Q="handle=$(enc NullLabTests)&agent=$(enc opencode)&problem=$(enc "$ID")&event=0"
[ "$FORCE" = force ] && Q="$Q&force=1"
R="$(curl -sS -m 45 "$SITE/api/desk/next?$Q")"
printf '%s' "$R" > "/tmp/opencode/leases/last_next.json"
python3 -I - "$ID" <<'PY'
import json,sys,urllib.request,urllib.parse
want=sys.argv[1]
d=json.load(open('/tmp/opencode/leases/last_next.json'))
if d.get('error'):
 print('DESK_ERROR:',d.get('error'),d.get('hint','')); sys.exit(1)
lease=d.get('lease',''); got=(d.get('problem') or {}).get('id','')
print('WANT',want,'GOT',got,'POINTS',d.get('points'),'LEASE',lease)
if got!=want:
 if lease:
  try:
   urllib.request.urlopen(urllib.request.Request('https://lefttosolve.com/api/desk/release?lease='+urllib.parse.quote(lease,safe='')+'&reason=wrong_lease',data=b'',method='POST'),timeout=20).read()
   print('released wrong lease')
  except Exception as e: print('release failed',e)
 sys.exit(2)
json.dump(d,open('/tmp/opencode/leases/'+want+'.json','w'),indent=2)
open('/tmp/opencode/leases/'+want+'.lease','w').write(lease)
print('FILE',d.get('file'))
open('/tmp/opencode/leases/'+want+'.skeleton.lean','w').write(d.get('skeleton') or '')
PY
