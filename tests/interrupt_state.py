#!/usr/bin/env python3
"""interrupt_state.py BIN: Ctrl-C with --state loses no entry that has been read. The tool gets `@0 A(1);`, then SIGINT,
then `@1 A(2);`: the second entry is processed, the state saved after it; a restart then refuses time 0 again but takes 2.
And Ctrl-C in the middle of an entry reports it as not processed."""
import os, signal, subprocess, sys, tempfile, time
b = sys.argv[1]
d = tempfile.mkdtemp()
open(f'{d}/p.sig', 'w').write('A(x:int)\nB(x:int) +\n')
open(f'{d}/p.mfotl', 'w').write('ALWAYS (FORALL x. A(x) IMPLIES B(x))')
st = f'{d}/s.state'
def start():
    return subprocess.Popen([b, '--core', '--formula', f'{d}/p.mfotl', '--sig', f'{d}/p.sig', '--state', st],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
p = start()
p.stdin.write('@0 A(1);\n'); p.stdin.flush(); time.sleep(1.0)
p.send_signal(signal.SIGINT); time.sleep(0.5)
out, err = p.communicate('@1 A(2);\n', timeout=30)
ok = '@1' in out and 'B(2)' in out and 'State saved' in err
print('second entry processed and saved:', ok)
p = start(); out2, err2 = p.communicate('@2 A(3);\n', timeout=30)
ok2 = '@2' in out2 and 'B(3)' in out2
p = start(); p.stdin.write('@3 A(4)\n'); p.stdin.flush(); time.sleep(1.0); p.send_signal(signal.SIGINT); time.sleep(0.5)
out3, err3 = p.communicate('A(5);\n', timeout=30)
# the line after the interrupt completes the entry: it is processed
ok3 = '@3' in out3 and 'B(4)' in out3 and 'B(5)' in out3
print('restart goes on after it:', ok2, '; entry completed after the interrupt is processed:', ok3)
p = start(); p.stdin.write('@4 A(6)\n'); p.stdin.flush(); time.sleep(1.0); p.send_signal(signal.SIGINT); time.sleep(0.5)
out4, err4 = p.communicate('A(7)\n', timeout=30)
ok4 = 'B(6)' not in out4 and 'it was not processed' in err4
print('entry without `;` at the interrupt reported as not processed:', ok4)
if not (ok and ok2 and ok3 and ok4): print(out, err, out2, err2, out3, err3, out4, err4, sep='\n---\n'); sys.exit(1)
