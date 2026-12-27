import UndecidableStandalone
open RCC5Undec POFreeLift
def at' : Atom → String | .eq => "eq" | .pp => "pp" | .ppi => "ppi" | .po => "po" | .dr => "dr"
def ser : Concept → List String → List String
  | .top, k => "T" :: k | .bot, k => "F" :: k
  | .atom a, k => "a" :: toString a :: k | .natom a, k => "n" :: toString a :: k
  | .and c d, k => "&" :: ser c (ser d k) | .or c d, k => "|" :: ser c (ser d k)
  | .ex r c, k => "E" :: at' r :: ser c k | .all r c, k => "A" :: at' r :: ser c k
def M1 : List Instr := [.inc false 1, .inc true 2, .dec false 0 3, .dec false 4 0, .dec true 0 5]
#eval IO.FS.writeFile "enc_top.txt" (" ".intercalate (ser (enc .top M1) []))
#eval IO.FS.writeFile "enc_bot.txt" (" ".intercalate (ser (enc .bot M1) []))
#eval (List.range 7).map fun k => let c := conf M1 k; (c.pc, c.a, c.b)
