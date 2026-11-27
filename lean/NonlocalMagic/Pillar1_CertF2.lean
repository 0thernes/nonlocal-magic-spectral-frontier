-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Auto-generated from data/certificates/F2_K3_2.json by scripts/emit_lean_pillar1.py.
module

public import NonlocalMagic.Pillar1_FastAuto

namespace NonlocalMagic.Pillar1

@[expose] public def f2_k3_2_tree_0 : DTree :=
  (DTree.split 1 3 true (DTree.split 1 5 true (DTree.split 1 9 true DTree.leaf (DTree.split 0 9 false DTree.leaf DTree.leaf)) (DTree.split 0 5 false (DTree.split 0 9 true (DTree.split 1 11 false DTree.leaf DTree.leaf) (DTree.split 1 11 false (DTree.split 0 19 true DTree.leaf DTree.leaf) (DTree.split 0 19 true DTree.leaf DTree.leaf))) (DTree.split 1 11 true (DTree.split 1 21 true DTree.leaf (DTree.split 0 21 false DTree.leaf DTree.leaf)) (DTree.split 0 11 false (DTree.split 0 21 true DTree.leaf DTree.leaf) (DTree.split 1 23 true DTree.leaf DTree.leaf))))) (DTree.split 0 3 false (DTree.split 0 5 true (DTree.split 1 7 false (DTree.split 0 9 true (DTree.split 1 13 false DTree.leaf DTree.leaf) (DTree.split 1 13 false DTree.leaf DTree.leaf)) (DTree.split 0 9 true DTree.leaf DTree.leaf)) (DTree.split 1 7 false (DTree.split 0 11 true (DTree.split 1 13 false DTree.leaf DTree.leaf) (DTree.split 1 13 false DTree.leaf DTree.leaf)) (DTree.split 0 11 true DTree.leaf DTree.leaf))) (DTree.split 1 7 true (DTree.split 1 13 true (DTree.split 1 25 true DTree.leaf DTree.leaf) (DTree.split 0 13 false DTree.leaf DTree.leaf)) (DTree.split 0 7 false (DTree.split 0 13 true DTree.leaf DTree.leaf) DTree.leaf))))

@[expose] public def f2_k3_2_tree_1 : DTree :=
  (DTree.split 1 3 false (DTree.split 0 3 true (DTree.split 1 5 false (DTree.split 0 5 true (DTree.split 1 9 false DTree.leaf (DTree.split 0 9 true DTree.leaf DTree.leaf)) DTree.leaf) (DTree.split 0 5 true (DTree.split 0 9 true DTree.leaf DTree.leaf) (DTree.split 1 11 false DTree.leaf DTree.leaf))) (DTree.split 1 5 false (DTree.split 0 7 true DTree.leaf DTree.leaf) (DTree.split 0 7 true (DTree.split 1 11 false DTree.leaf DTree.leaf) (DTree.split 1 11 false DTree.leaf DTree.leaf)))) (DTree.split 0 3 true (DTree.split 0 5 true (DTree.split 1 14 false DTree.leaf (DTree.split 0 9 true DTree.leaf DTree.leaf)) (DTree.split 1 14 false DTree.leaf DTree.leaf)) (DTree.split 1 7 false (DTree.split 0 7 true (DTree.split 1 13 false DTree.leaf DTree.leaf) (DTree.split 1 13 false DTree.leaf DTree.leaf)) (DTree.split 0 7 true DTree.leaf DTree.leaf))))

public theorem f2_k3_2_ok_0 : checkTree2 F2_fast 3 2 1 1 2 2 f2_k3_2_tree_0 = true := by decide
public theorem f2_k3_2_ok_1 : checkTree2 F2_fast 3 2 1 2 2 4 f2_k3_2_tree_1 = true := by decide

end NonlocalMagic.Pillar1
