"""Client: py -X utf8 lcheck.py file.lean  -> prints messages, exit code 0 iff no errors/sorries."""
import sys, json, urllib.request
src=open(sys.argv[1],encoding="utf-8-sig").read()
port=sys.argv[2] if len(sys.argv)>2 else "8741"
req=urllib.request.Request("http://127.0.0.1:"+port+"/check",data=src.encode("utf-8"),method="POST")
r=json.loads(urllib.request.urlopen(req,timeout=7200).read())
print(r["out"]); print("RC",r["rc"]); sys.exit(r["rc"])

