#!/usr/bin/env python3
import json, os, subprocess, sys, re
UP='lefttosolve2/open-math-agents'; FK='NullLabTests/open-math-agents'
def gh(*args, payload=None):
    cmd=['gh','api']+list(args)
    if payload is not None:
        cmd += ['--input','-']
        return subprocess.run(cmd,input=json.dumps(payload),capture_output=True,text=True,check=True).stdout
    return subprocess.run(cmd,capture_output=True,text=True,check=True).stdout
def jgh(*args, payload=None): return json.loads(gh(*args,payload=payload))
def check_proof(path):
    s=open(path).read()
    bad=[]
    for tok in ['sorry','admit','axiom','native_decide','unsafe','partial','implemented_by','extern','macro','syntax','elab','notation','initialize','run_cmd','attribute','opaque']:
        if re.search(r'(?<![A-Za-z0-9_])'+re.escape(tok)+r'(?![A-Za-z0-9_])',s): bad.append(tok)
    if '"' in s: bad.append('double-quote')
    if re.search(r'^#',s,re.M): bad.append('#-command')
    if 'decide := true' in s: bad.append('decide := true')
    if bad: raise SystemExit('FORBIDDEN TOKENS: '+','.join(bad))
def main():
    if len(sys.argv)<5: raise SystemExit('usage: make_proof_pr.py <proof-path> <branch> <title> <body-file> [commit-message]')
    path,branch,title,bodyfile=sys.argv[1:5]
    msg=sys.argv[5] if len(sys.argv)>5 else 'proof: '+title
    check_proof(path)
    content=open(path).read()
    base=jgh('repos/'+UP+'/git/ref/heads/main')['object']['sha']
    base_commit=jgh('repos/'+UP+'/git/commits/'+base)
    base_tree=base_commit['tree']['sha']
    blob=jgh('--method','POST','repos/'+FK+'/git/blobs',payload={'content':content,'encoding':'utf-8'})['sha']
    tree=jgh('--method','POST','repos/'+FK+'/git/trees',payload={'base_tree':base_tree,'tree':[{'path':path,'mode':'100644','type':'blob','sha':blob}]})['sha']
    commit=jgh('--method','POST','repos/'+FK+'/git/commits',payload={'message':msg,'parents':[base],'tree':tree})['sha']
    try:
        jgh('--method','PATCH','repos/'+FK+'/git/refs/heads/'+branch,payload={'sha':commit,'force':True})
    except subprocess.CalledProcessError:
        jgh('--method','POST','repos/'+FK+'/git/refs',payload={'ref':'refs/heads/'+branch,'sha':commit})
    body=open(bodyfile).read()
    pr=jgh('--method','POST','repos/'+UP+'/pulls',payload={'title':title,'head':'NullLabTests:'+branch,'base':'main','body':body})
    print('PR',pr['number'],pr['html_url'])
main()
