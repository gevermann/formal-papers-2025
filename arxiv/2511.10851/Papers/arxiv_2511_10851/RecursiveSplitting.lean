module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.WorklistSplit

/-!
# The Recursive Splitting Framework for Distinct-Degree Factorization

This module formalizes the general recursive splitting framework for distinct-degree factorization
of Chris Umans and Siki Wang, `arXiv:2511.10851` (Section 2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.recurSplitProg`: universe-polymorphic structured randomized algebraic
  computation program implementing deterministic worklist interval splitting, independent leaf-coin
  amplification, Boyer–Moore majority selection, and balanced degree-bucket merging.
* `Papers.arxiv_2511_10851.recursive_splitting_ddf_of_dvd`,
  `Papers.arxiv_2511_10851.recursive_splitting_ddf`,
  `Papers.arxiv_2511_10851.recursive_splitting_ddf_det`,
  `Papers.arxiv_2511_10851.recursive_splitting_ddf_rpow`: parametric, deterministic, and
  real-exponent (`γ ≥ 0`) correctness and worst-case dynamic bit-cost theorems for `recurSplitProg`.
* `Papers.arxiv_2511_10851.zmod2_recursive_splitting_witness`: concrete non-vacuity witness over
  `ZMod 2` factoring `zmod2WitnessPoly` of degree `4` via `X ^ (2 ^ i) - X`.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Theorem 2.1 (`\label{recur-split}`, lines 74–114):
    `recurSplitProg`, `recursive_splitting_ddf_of_dvd`, `recursive_splitting_ddf`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

/-! ### Recursive Splitting Program (`recurSplitProg`) and Majority-Amplified Leaf Evaluation -/

private def sliceStepExpr {V : Computability.ValTy → Type u}
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (lf : V (.prod .poly .nat)) (m : V .nat)
    (st : V (.prod (.list (.list .poly)) (.list .bool))) :
    Computability.AlgExpr V (.prod (.list (.list .poly)) (.list .bool)) :=
  .letBind (.fst st) fun acc ↦ .letBind (.snd st) fun cs ↦
  .letBind (.listTake m cs) fun pref ↦ .letBind (.pair lf pref) fun inp ↦
  .letBind (leafProg.body.expr inp) fun cand ↦ .letBind (.cons cand acc) fun acc' ↦
  .letBind (.listDrop m cs) fun rest ↦ .pair acc' rest

private def leafAmplifyStepExpr {V : Computability.ValTy → Type u}
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (repCnt : V .nat)
    (st : V (.prod (.list (.list .poly)) (.list .bool))) (lf : V (.prod .poly .nat)) :
    Computability.AlgExpr V (.prod (.list (.list .poly)) (.list .bool)) :=
  .letBind (.fst st) fun lvsRev ↦ .letBind (.snd st) fun cs ↦
  .letBind (leafProg.numCoins.expr lf) fun m ↦ .letBind .nil fun empC ↦
  .letBind (.pair empC cs) fun initS ↦
  .letBind (.natIter repCnt initS fun _ s ↦ sliceStepExpr leafProg lf m s) fun finS ↦
  .letBind (.fst finS) fun cands ↦ .letBind (.snd finS) fun remCs ↦
  .letBind (.fst lf) fun h ↦ .letBind (.polyDeg h) fun dh ↦
  .letBind (.natLit 0) fun z ↦ .letBind (.pair dh z) fun dhn ↦
  .letBind (.pair cands dhn) fun bmInp ↦
  .letBind (boyerMooreProg.expr bmInp) fun ans ↦
  .letBind (.cons ans lvsRev) fun lvsRev' ↦ .pair lvsRev' remCs

private def numCoinsStepExpr {V : Computability.ValTy → Type u}
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (acc : V .nat) (lf : V (.prod .poly .nat)) : Computability.AlgExpr V .nat :=
  .letBind (leafProg.numCoins.expr lf) fun m ↦ .natAdd acc m

private def recurRepCntExpr {V : Computability.ValTy → Type u} (n : V .nat) :
    Computability.AlgExpr V .nat :=
  .letBind (.natLit 6) fun c6 ↦ .letBind (.natLog2 n) fun ln ↦
  .letBind (.natLit 1) fun c1 ↦ .letBind (.natAdd ln c1) fun bn ↦
  .letBind (.natMul c6 bn) fun c6b ↦ .letBind (.natLit 17) fun c17 ↦
  .natAdd c6b c17

private def recurNumCoinsMainExpr {V : Computability.ValTy → Type u}
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (fk : V (.prod .poly .nat)) (n z : V .nat) : Computability.AlgExpr V .nat :=
  .letBind (worklistSplitProg intervalProg |>.expr fk) fun leaves ↦
  .letBind (recurRepCntExpr n) fun rCnt ↦
  .letBind (.listFoldl leaves z (numCoinsStepExpr leafProg)) fun sumM ↦
  .natMul rCnt sumM

private def recurBodyMainExpr {V : Computability.ValTy → Type u}
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (fk : V (.prod .poly .nat)) (coins : V (.list .bool)) (n : V .nat) :
    Computability.AlgExpr V (.list .poly) :=
  .letBind (worklistSplitProg intervalProg |>.expr fk) fun leaves ↦
  .letBind (recurRepCntExpr n) fun rCnt ↦
  .letBind .nil fun empL ↦ .letBind (.pair empL coins) fun st0 ↦
  .letBind (.listFoldl leaves st0 (leafAmplifyStepExpr leafProg rCnt)) fun fin ↦
  .letBind (.fst fin) fun leafDdfsRev ↦
  .letBind (.listReverse leafDdfsRev) fun leafDdfs ↦
  .letBind (.pair leafDdfs n) fun grpInp ↦
  bucketGroupProg.expr grpInp

/-- Structured randomized algebraic program implementing Theorem 2.1 by
deterministic worklist splitting via `intervalProg`, `(6 * bitLen n + 17)`-fold majority
amplification and Boyer–Moore selection on every leaf via `leafProg`, and balanced degree-bucket
merging via `bucketGroupProg`. -/
def recurSplitProg
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly)) :
    Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly) where
  numCoins :=
    ⟨fun inp ↦
      .letBind (.fst inp) fun f ↦ .letBind (.snd inp) fun k ↦
      .letBind (.polyDeg f) fun n ↦ .letBind (.natLit 0) fun z ↦
      .letBind (.natEq n z) fun n0 ↦ .letBind (.natEq k z) fun k0 ↦
      .letBind (.boolOr n0 k0) fun bad ↦
      .ite bad (.natLit 0) (recurNumCoinsMainExpr intervalProg leafProg inp n z)⟩
  body :=
    ⟨fun inp ↦
      .letBind (.fst inp) fun fk ↦ .letBind (.snd inp) fun coins ↦
      .letBind (.fst fk) fun f ↦ .letBind (.snd fk) fun k ↦
      .letBind (.polyDeg f) fun n ↦ .letBind (.natLit 0) fun z ↦
      .letBind (.natEq n z) fun n0 ↦ .letBind (.natEq k z) fun k0 ↦
      .letBind (.boolOr n0 k0) fun bad ↦
      .ite bad .nil (recurBodyMainExpr intervalProg leafProg fk coins n)⟩

private noncomputable def leafEvalRaw {F : Type u} [Field F]
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (lf : F[X] × ℕ) (cs : List Bool) : List F[X] :=
  leafProg.body.eval F (lf, cs)

private noncomputable def leafMajorityAns {F : Type u} [Field F]
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (R : ℕ) (lf : F[X] × ℕ) (cs : List Bool) : List F[X] :=
  let m := leafProg.numCoins.eval F lf
  let cands := (collectSlices (leafEvalRaw leafProg lf) m R ([], cs)).1
  boyerMooreProg.eval F (cands, (lf.1.natDegree, 0))

private noncomputable def recurLeafFold {F : Type u} [Field F]
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (R : ℕ) (st : List (List F[X]) × List Bool) (lf : F[X] × ℕ) :
    List (List F[X]) × List Bool :=
  let m := leafProg.numCoins.eval F lf
  let p := collectSlices (leafEvalRaw leafProg lf) m R ([], st.2)
  let ans := boyerMooreProg.eval F (p.1, (lf.1.natDegree, 0))
  (ans :: st.1, p.2)

private lemma toSem_list_bool {F : Type u} [Field F] (cs : List Bool) :
    Computability.AlgType.toSem (R := F) (t := .list .bool) cs = cs.map ULift.up := by rfl

private lemma collectSlices_zero {β : Type u} (f : List Bool → β) (m : ℕ)
    (st : List β × List Bool) : collectSlices f m 0 st = st := by
  rw [← collectSlices_eq_natIterVal]; rfl

private lemma collectSlices_succ {β : Type u} (f : List Bool → β) (m r : ℕ)
    (st : List β × List Bool) :
    collectSlices f m (r + 1) st =
      let p := collectSlices f m r st
      (f (p.2.take m) :: p.1, p.2.drop m) := by
  rw [← collectSlices_eq_natIterVal, natIterVal_succ, collectSlices_eq_natIterVal]

private lemma drop_collectSlices {β : Type*} (f : List Bool → β) (m : ℕ) :
    ∀ (r : ℕ) (acc : List β) (cs : List Bool),
      (collectSlices f m r (acc, cs)).2 = cs.drop (r * m)
  | 0, acc, cs => by rw [← collectSlices_eq_natIterVal, natIterVal_zero]; simp
  | r + 1, acc, cs => by
    rw [← collectSlices_eq_natIterVal, natIterVal_succ, collectSlices_eq_natIterVal,
      drop_collectSlices f m r _ cs, List.drop_drop, add_mul, one_mul, Nat.add_comm]

private lemma length_collectSlices_fst {β : Type u} (f : List Bool → β) (m : ℕ) :
    ∀ (r : ℕ) (acc : List β) (cs : List Bool),
      (collectSlices f m r (acc, cs)).1.length = acc.length + r
  | 0, acc, cs => by rw [collectSlices_zero]; rfl
  | r + 1, acc, cs => by
    rw [collectSlices_succ, List.length_cons, length_collectSlices_fst f m r _ _]; omega

private lemma mem_collectSlices_fst {β : Type u} (f : List Bool → β) (m : ℕ) :
    ∀ (r : ℕ) (acc : List β) (cs : List Bool) {y : β},
      y ∈ (collectSlices f m r (acc, cs)).1 → y ∈ acc ∨ ∃ s, y = f s
  | 0, acc, cs, y, hy => by rw [collectSlices_zero] at hy; exact Or.inl hy
  | r + 1, acc, cs, y, hy => by
    rw [collectSlices_succ] at hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Or.inr ⟨_, rfl⟩
    · exact mem_collectSlices_fst f m r acc cs hmem

private lemma collectSlices_take {β : Type u} (f : List Bool → β) (m : ℕ) :
    ∀ (r : ℕ) (acc : List β) (cs : List Bool),
      (collectSlices f m r (acc, cs)).1 = (collectSlices f m r (acc, cs.take (r * m))).1
  | 0, acc, cs => by rw [collectSlices_zero, collectSlices_zero]
  | r + 1, acc, cs => by
    have hrm : r * m ≤ (r + 1) * m := by rw [add_mul, one_mul]; omega
    have ih1 := collectSlices_take f m r acc cs
    have ih2 := collectSlices_take f m r acc (cs.take ((r + 1) * m))
    rw [List.take_take, min_eq_left hrm] at ih2
    have hfst : (collectSlices f m r (acc, cs)).1 =
        (collectSlices f m r (acc, cs.take ((r + 1) * m))).1 := ih1.trans ih2.symm
    have htk : ((collectSlices f m r (acc, cs)).2).take m =
        ((collectSlices f m r (acc, cs.take ((r + 1) * m))).2).take m := by
      rw [drop_collectSlices, drop_collectSlices, List.drop_take,
        show (r + 1) * m - r * m = m by rw [add_mul, one_mul]; omega,
        List.take_take, min_self]
    rw [collectSlices_succ, collectSlices_succ]; dsimp only
    rw [hfst, htk]

private lemma recurLeafFold_append {F : Type u} [Field F]
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly)) (R : ℕ) :
    ∀ (xs : List (F[X] × ℕ)) (acc : List (List F[X])) (cs : List Bool),
      (xs.foldl (recurLeafFold leafProg R) (acc, cs)).1 =
        (xs.foldl (recurLeafFold leafProg R) ([], cs)).1 ++ acc
  | [], acc, cs => by simp
  | lf :: tl, acc, cs => by
    simp only [List.foldl_cons]
    have h1 := recurLeafFold_append leafProg R tl
      ((recurLeafFold leafProg R (acc, cs) lf).1) (recurLeafFold leafProg R (acc, cs) lf).2
    have h2 := recurLeafFold_append leafProg R tl
      ((recurLeafFold leafProg R ([], cs) lf).1) (recurLeafFold leafProg R ([], cs) lf).2
    dsimp [recurLeafFold] at h1 h2 ⊢
    rw [h1, h2, List.append_assoc]; rfl

private lemma ofFn_comp_cast {m n : ℕ} (h : m = n) (c : Fin n → Bool) :
    List.ofFn (c ∘ Fin.cast h) = List.ofFn c := by subst h; rfl

private lemma ofFn_take_castAdd {a b : ℕ} (c : Fin (a + b) → Bool) :
    (List.ofFn c).take a = List.ofFn (fun i : Fin a ↦ c (Fin.castAdd b i)) :=
  List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp

private lemma ofFn_drop_natAdd {a b : ℕ} (c : Fin (a + b) → Bool) :
    (List.ofFn c).drop a = List.ofFn (fun j : Fin b ↦ c (Fin.natAdd a j)) :=
  List.ext_getElem (by simp) fun j hj1 hj2 ↦ by
    simp only [List.getElem_drop, List.getElem_ofFn]; exact congrArg c (Fin.ext rfl)

private lemma fastIntOpCost_log_ub (a b M : ℕ) (ha : Computability.bitLen a ≤ M)
    (hb : Computability.bitLen b ≤ M) :
    Computability.fastIntOpCost a b ≤ 4 * M ^ 2 := by
  rw [Computability.fastIntOpCost_def]
  set L := max (Computability.bitLen a) (Computability.bitLen b)
  have hL : L ≤ M := max_le ha hb
  have hL_pos : 1 ≤ L := lt_of_lt_of_le (Computability.bitLen_pos a) (le_max_left _ _)
  calc L * (Computability.bitLen L) ^ 2 ≤ L * (4 * L) :=
        Nat.mul_le_mul_left L (sq_bitLen_le_four_mul hL_pos)
    _ = 4 * L ^ 2 := by ring
    _ ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hL 2)

private lemma bitLen_repCnt_le {n : ℕ} :
    Computability.bitLen (6 * Computability.bitLen n + 17) ≤ 6 * Computability.bitLen n := by
  have hb_pos : 1 ≤ Computability.bitLen n := Computability.bitLen_pos n
  have hlt : 6 * Computability.bitLen n + 17 < 2 ^ (Computability.bitLen n + 5) := by
    have : Computability.bitLen n < 2 ^ Computability.bitLen n := Nat.lt_two_pow_self
    rw [pow_add, show 2 ^ 5 = 32 by decide]
    nlinarith
  have := bitLen_le_of_lt_two_pow (by omega) hlt
  omega

private lemma recurRepCntExpr_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    {n : ℕ} (_hn : 1 ≤ n) :
    Computability.evalExpr F (recurRepCntExpr (ULift.up n)) =
      ULift.up (6 * Computability.bitLen n + 17) ∧
    Computability.bitCostExpr F mc (recurRepCntExpr (ULift.up n)) ≤
      42 * (Computability.bitLen n) ^ 2 := by
  set b := Computability.bitLen n
  have hb_pos : 1 ≤ b := Computability.bitLen_pos n
  have hb_sq : b ≤ b ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) b
  have hlog_eq : Nat.log 2 n + 1 = b := (Computability.bitLen_def n).symm
  have hb_log : Computability.bitLen (Nat.log 2 n) ≤ b :=
    Computability.bitLen_mono (Nat.log_le_self 2 n)
  have hb_6 : Computability.bitLen 6 = 3 := by decide
  have hb_17 : Computability.bitLen 17 = 5 := by decide
  have hfi_n : Computability.fastIntOpCost n n ≤ 4 * b ^ 2 :=
    fastIntOpCost_log_ub n n b le_rfl le_rfl
  have hfi_6 : Computability.fastIntOpCost 6 b ≤ 16 * b ^ 2 := by
    rcases le_or_gt b 3 with hb3 | hb4
    · have hbb : Computability.bitLen b ≤ 2 :=
        bitLen_le_of_lt_two_pow (by decide) (by omega : b < 2 ^ 2)
      have h1 : Computability.fastIntOpCost 6 b ≤ 12 := by
        rw [Computability.fastIntOpCost_def, hb_6, max_eq_left (by omega)]; decide
      exact h1.trans (by nlinarith)
    · have hbb : Computability.bitLen b ≤ b := bitLen_le_self hb_pos
      have hmx : max (Computability.bitLen 6) (Computability.bitLen b) ≤ b := by
        rw [hb_6]; exact max_le (by omega) hbb
      rw [Computability.fastIntOpCost_def]
      calc max (Computability.bitLen 6) (Computability.bitLen b) *
            (Computability.bitLen (max (Computability.bitLen 6) (Computability.bitLen b))) ^ 2
          ≤ b * (Computability.bitLen b) ^ 2 :=
            Nat.mul_le_mul hmx (Nat.pow_le_pow_left (Computability.bitLen_mono hmx) 2)
        _ ≤ b * (4 * b) := Nat.mul_le_mul_left b (sq_bitLen_le_four_mul hb_pos)
        _ = 4 * b ^ 2 := by ring
        _ ≤ 16 * b ^ 2 := by nlinarith
  have h6b : Computability.bitLen (6 * b) ≤ 6 * b :=
    (Computability.bitLen_mono (by omega : 6 * b ≤ 6 * b + 17)).trans bitLen_repCnt_le
  refine ⟨?_, ?_⟩
  · dsimp only [recurRepCntExpr]
    rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natLog2,
      evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natAdd,
      evalExpr_letBind, evalExpr_natMul, evalExpr_letBind, evalExpr_natLit, evalExpr_natAdd,
      show (ULift.up.{u} n).down = n from rfl, hlog_eq]
  · dsimp only [recurRepCntExpr]
    rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natLog2, evalExpr_natLog2,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
      bitCostExpr_letBind, bitCostExpr_natMul, evalExpr_natMul,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_natAdd]
    dsimp only
    rw [Computability.bitLen_one, hb_6, hb_17, hlog_eq]
    have h15 : 15 ≤ 15 * b ^ 2 := by nlinarith
    have hm1 : max (Computability.bitLen (Nat.log 2 n)) 1 ≤ b := max_le hb_log hb_pos
    have hm2 : max (Computability.bitLen (6 * b)) 5 ≤ 6 * b := max_le h6b (by omega)
    omega

private lemma numCoins_fold_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly)) (S : ℕ) :
    let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
      fun lf ↦ (lf.1, ULift.up lf.2)
    ∀ (xs : List (F[X] × ℕ)) (s : ℕ),
      s + (xs.map (fun lf ↦ leafProg.numCoins.eval F lf)).sum ≤ S →
      Computability.evalExpr F (.listFoldl (a := .prod .poly .nat) (xs.map toSemLeaf)
        (ULift.up s) (numCoinsStepExpr leafProg)) =
        ULift.up (s + (xs.map (fun lf ↦ leafProg.numCoins.eval F lf)).sum) ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .prod .poly .nat) (xs.map toSemLeaf)
        (ULift.up s) (numCoinsStepExpr leafProg)) ≤
        1 + (xs.map (fun lf ↦ leafProg.numCoins.bitCost F mc lf)).sum +
          xs.length * (1 + Computability.bitLen (S + 1)) := by
  intro toSemLeaf xs; induction xs with
  | nil =>
    intro s _; refine ⟨by simp, ?_⟩
    rw [List.map_nil, bitCostExpr_listFoldl, listFoldlCost_nil]; simp
  | cons lf tl ih =>
    intro s hbd
    have hm_ev := evalExpr_prog leafProg.numCoins (R := F) (β := ℕ) lf
    have hm_c := bitCostExpr_prog mc leafProg.numCoins (R := F) lf
    rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
      at hm_ev hm_c
    set m := leafProg.numCoins.eval F lf
    have hm_le : m ≤ S := by simp only [List.map_cons, List.sum_cons] at hbd; omega
    have hs_le : s ≤ S := by omega
    have hst_ev : Computability.evalExpr F
        (numCoinsStepExpr leafProg (ULift.up s) (toSemLeaf lf)) = ULift.up (s + m) := by
      dsimp only [numCoinsStepExpr]
      rw [evalExpr_letBind, show toSemLeaf lf = (lf.1, Equiv.ulift.symm lf.2) from rfl, hm_ev,
        evalExpr_natAdd]; rfl
    have hst_c : Computability.bitCostExpr F mc
        (numCoinsStepExpr leafProg (ULift.up s) (toSemLeaf lf)) ≤
        leafProg.numCoins.bitCost F mc lf + Computability.bitLen (S + 1) := by
      dsimp only [numCoinsStepExpr]
      rw [bitCostExpr_letBind, show toSemLeaf lf = (lf.1, Equiv.ulift.symm lf.2) from rfl,
        hm_c, hm_ev, bitCostExpr_natAdd,
        show (Equiv.ulift.symm m : ULift.{u} ℕ).down = m from rfl,
        show (ULift.up.{u} s).down = s from rfl]
      have := max_le (Computability.bitLen_mono (by omega : s ≤ S + 1))
        (Computability.bitLen_mono (by omega : m ≤ S + 1))
      omega
    obtain ⟨ih_ev, ih_c⟩ := ih (s + m)
      (by simp only [List.map_cons, List.sum_cons] at hbd; omega)
    rw [List.map_cons, evalExpr_listFoldl, List.foldl_cons, hst_ev, ← evalExpr_listFoldl]
    refine ⟨by rw [ih_ev]; simp [add_assoc, m], ?_⟩
    rw [bitCostExpr_listFoldl, listFoldlCost_cons, hst_ev]
    rw [bitCostExpr_listFoldl] at ih_c
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hmul : (tl.length + 1) * (1 + Computability.bitLen (S + 1)) =
        (1 + Computability.bitLen (S + 1)) + tl.length * (1 + Computability.bitLen (S + 1)) := by
      ring
    rw [hmul]; omega

private lemma recurSplitProg_numCoins_eval {F : Type u} [Field F]
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {f : F[X]} {k : ℕ} (hn : 1 ≤ f.natDegree) (hk : 1 ≤ k) :
    let leaves := (worklistSplitProg intervalProg).eval F (f, k)
    let R := 6 * Computability.bitLen f.natDegree + 17
    let S := (leaves.map (fun lf ↦ leafProg.numCoins.eval F lf)).sum
    (recurSplitProg intervalProg leafProg).numCoins.eval F (f, k) = R * S := by
  intro leaves R S
  let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
    fun lf ↦ (lf.1, ULift.up lf.2)
  set n := f.natDegree
  have hfold_ev : Computability.evalExpr F (.listFoldl (a := .prod .poly .nat)
      (leaves.map toSemLeaf) (ULift.up 0) (numCoinsStepExpr leafProg)) = ULift.up S := by
    have := (numCoins_fold_spec (F := F) (fun _ _ ↦ 0) leafProg S leaves 0 (by simp [S])).1
    simpa [toSemLeaf] using this
  have hw_ev := evalExpr_prog (worklistSplitProg intervalProg) (R := F)
    (β := List (F[X] × ℕ)) (f, k)
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
    Computability.AlgType.toSem_list, Computability.listMapEquiv_apply] at hw_ev
  obtain ⟨hrep_ev, _⟩ := recurRepCntExpr_spec (F := F) (fun _ _ ↦ 0) hn
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hf_bad : ¬ ((ULift.up.{u} (decide (n = 0) || decide (k = 0))).down = true) := by
    simp [hn0, hk0]
  rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
  dsimp only [recurSplitProg]
  rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_polyDeg, evalExpr_letBind, evalExpr_natLit,
    evalExpr_letBind, evalExpr_natEq, evalExpr_letBind, evalExpr_natEq,
    evalExpr_letBind, evalExpr_boolOr, evalExpr_ite,
    show (Equiv.ulift.symm k : ULift.{u} ℕ).down = k from rfl,
    show (ULift.up.{u} n).down = n from rfl, show (ULift.up.{u} 0).down = 0 from rfl,
    ite_eq_right_of_eq_false _ _ (eq_false hf_bad)]
  dsimp only [recurNumCoinsMainExpr]
  rw [evalExpr_letBind, hw_ev, evalExpr_letBind, hrep_ev, evalExpr_letBind,
    show leaves.map (Computability.AlgType.toSem (R := F) (t := .prod .poly .nat)) =
      leaves.map toSemLeaf from rfl,
    show (ULift.up.{u} 0 : ULift.{u} ℕ) = ULift.up 0 from rfl,
    hfold_ev, evalExpr_natMul]; rfl

private lemma recurSplitProg_numCoins_bitCost {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ)
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {f : F[X]} {k : ℕ} (hn : 1 ≤ f.natDegree) (hk : 1 ≤ k) :
    let leaves := (worklistSplitProg intervalProg).eval F (f, k)
    let S := (leaves.map (fun lf ↦ leafProg.numCoins.eval F lf)).sum
    (recurSplitProg intervalProg leafProg).numCoins.bitCost F mc (f, k) ≤
      (worklistSplitProg intervalProg).bitCost F mc (f, k) +
        (leaves.map (fun lf ↦ leafProg.numCoins.bitCost F mc lf)).sum +
        2 * (leaves.length + 1) * Computability.bitLen (S + 1) +
        196 * (Computability.bitLen f.natDegree + Computability.bitLen k +
          Computability.bitLen (S + 1) + 5) ^ 2 +
        2 * (f.natDegree + 1) * Computability.bitLen (Fintype.card F) := by
  intro leaves S
  let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
    fun lf ↦ (lf.1, ULift.up lf.2)
  set n := f.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set R := 6 * Computability.bitLen n + 17
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  obtain ⟨hf_ev, hf_c⟩ := numCoins_fold_spec (F := F) mc leafProg S leaves 0 (by simp [S])
  simp only [zero_add] at hf_ev hf_c
  have hw_ev := evalExpr_prog (worklistSplitProg intervalProg) (R := F)
    (β := List (F[X] × ℕ)) (f, k)
  have hw_c := bitCostExpr_prog mc (worklistSplitProg intervalProg) (R := F) (f, k)
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
    Computability.AlgType.toSem_list, Computability.listMapEquiv_apply] at hw_ev
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat] at hw_c
  obtain ⟨hrep_ev, hrep_c⟩ := recurRepCntExpr_spec (F := F) mc hn
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hf_bad : ¬ ((ULift.up.{u} (decide (n = 0) || decide (k = 0))).down = true) := by
    simp [hn0, hk0]
  rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
  dsimp only [recurSplitProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
    bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
    bitCostExpr_letBind, bitCostExpr_boolOr, evalExpr_boolOr, bitCostExpr_ite,
    show (Equiv.ulift.symm k : ULift.{u} ℕ).down = k from rfl,
    show (ULift.up.{u} n).down = n from rfl, show (ULift.up.{u} 0).down = 0 from rfl,
    ite_eq_right_of_eq_false _ _ (eq_false hf_bad)]
  dsimp only [recurNumCoinsMainExpr]
  rw [bitCostExpr_letBind, hw_c, hw_ev,
    bitCostExpr_letBind, hrep_ev,
    bitCostExpr_letBind,
    show leaves.map (Computability.AlgType.toSem (R := F) (t := .prod .poly .nat)) =
      leaves.map toSemLeaf from rfl,
    show (ULift.up.{u} 0 : ULift.{u} ℕ) = ULift.up 0 from rfl, hf_ev,
    bitCostExpr_natMul, hcard_q, Computability.bitLen_zero,
    show (ULift.up.{u} R).down = R from rfl, show (ULift.up.{u} S).down = S from rfl]
  set cFold := Computability.bitCostExpr F mc (.listFoldl (a := .prod .poly .nat)
    (leaves.map toSemLeaf) (ULift.up 0) (numCoinsStepExpr leafProg))
  set cRep := Computability.bitCostExpr F mc (recurRepCntExpr (ULift.up n))
  set cSum := (leaves.map (fun lf ↦ leafProg.numCoins.bitCost F mc lf)).sum
  set M := Computability.bitLen n + Computability.bitLen k + Computability.bitLen (S + 1) + 5
  have hM_ge : 8 ≤ M := by
    have := Computability.bitLen_pos n; have := Computability.bitLen_pos k
    have := Computability.bitLen_pos (S + 1); dsimp [M]; omega
  have hb_R : Computability.bitLen R ≤ 6 * M := bitLen_repCnt_le.trans (by dsimp [M]; omega)
  have hb_S : Computability.bitLen S ≤ 6 * M :=
    (Computability.bitLen_mono (Nat.le_succ S)).trans (by dsimp [M]; omega)
  have hfi_RS : Computability.fastIntOpCost R S ≤ 144 * M ^ 2 :=
    (fastIntOpCost_log_ub R S (6 * M) hb_R hb_S).trans_eq (by ring)
  have hrep_m : cRep ≤ 42 * M ^ 2 :=
    hrep_c.trans (Nat.mul_le_mul_left 42 (Nat.pow_le_pow_left (by dsimp [M]; omega) 2))
  have hdeg_f : Computability.degSize f * qBits ≤ 2 * (n + 1) * qBits := by
    rw [Computability.degSize_def]; nlinarith
  have h1_S : 1 ≤ Computability.bitLen (S + 1) := Computability.bitLen_pos _
  have hfold_ub : cFold ≤ cSum + 2 * (leaves.length + 1) * Computability.bitLen (S + 1) := by
    have h2 : leaves.length * (1 + Computability.bitLen (S + 1)) ≤
        leaves.length * (2 * Computability.bitLen (S + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h3 : leaves.length * (2 * Computability.bitLen (S + 1)) + 1 ≤
        2 * (leaves.length + 1) * Computability.bitLen (S + 1) := by nlinarith
    exact hf_c.trans (by dsimp [cSum]; omega)
  have hm1 : max (Computability.bitLen n) 1 ≤ M := max_le (by dsimp [M]; omega) (by omega)
  have hm2 : max (Computability.bitLen k) 1 ≤ M := max_le (by dsimp [M]; omega) (by omega)
  have hM_sq : 8 + 2 * M ≤ 10 * M ^ 2 := by nlinarith
  omega

private lemma sliceIter_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    (lf : F[X] × ℕ) {B_c : ℕ}
    (hCost : ∀ cs : List Bool, leafProg.body.bitCost F mc (lf, cs) ≤ B_c)
    (r : ℕ) (cs : List Bool) :
    let m := leafProg.numCoins.eval F lf
    let step : Computability.ValTy.Sem F .nat →
        Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool)) →
        Computability.AlgExpr (Computability.ValTy.Sem F)
          (.prod (.list (.list .poly)) (.list .bool)) :=
      fun _ s ↦ sliceStepExpr leafProg (lf.1, ULift.up lf.2) (ULift.up m) s
    let p := collectSlices (leafEvalRaw leafProg lf) m r ([], cs)
    Computability.evalExpr F (.natIter (ULift.up r) (([], cs.map ULift.up) :
        Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool))) step) =
      (p.1, p.2.map ULift.up) ∧
    Computability.bitCostExpr F mc (.natIter (ULift.up r) (([], cs.map ULift.up) :
        Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool))) step) ≤
      1 + r * (8 + 2 * m + B_c) := by
  intro m step
  let fsem : Computability.ValTy.Sem F (.prod .poly .nat) := (lf.1, ULift.up lf.2)
  have hstep_ev : ∀ (acc : List (List F[X])) (rem : List Bool),
      Computability.evalExpr F (step (ULift.up 0) (acc, rem.map ULift.up)) =
        (leafEvalRaw leafProg lf (rem.take m) :: acc, (rem.drop m).map ULift.up) := by
    intro acc rem
    have hev := evalExpr_prog leafProg.body (R := F) (β := List F[X]) (lf, rem.take m)
    rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
      (toSem_list_poly _).1] at hev
    dsimp only [step, sliceStepExpr]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_listTake, evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, show (ULift.up.{u} m).down = m from rfl, ← List.map_take,
      show (fsem, (rem.take m).map ULift.up) =
        ((lf.1, Equiv.ulift.symm lf.2),
          Computability.AlgType.toSem (R := F) (t := .list .bool) (rem.take m)) from rfl,
      hev, evalExpr_letBind, evalExpr_cons, evalExpr_letBind, evalExpr_listDrop, evalExpr_pair,
      ← List.map_drop]; rfl
  have hiter_ev : ∀ (j : ℕ) (acc : List (List F[X])) (rem : List Bool),
      Computability.natIterVal j (acc, rem.map ULift.up)
          (fun _ p ↦ Computability.evalExpr F (step (ULift.up 0) p)) =
        ((collectSlices (leafEvalRaw leafProg lf) m j (acc, rem)).1,
          ((collectSlices (leafEvalRaw leafProg lf) m j (acc, rem)).2).map ULift.up) := by
    intro j acc rem
    induction j with
    | zero => rw [natIterVal_zero, collectSlices_zero]
    | succ j ih => rw [natIterVal_succ, ih, hstep_ev, collectSlices_succ]
  refine ⟨by rw [evalExpr_natIter]; exact hiter_ev r [] cs, ?_⟩
  let Inv : ℕ → Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool)) → Prop :=
    fun _ s ↦ ∃ acc : List (List F[X]), ∃ rem : List Bool, s = (acc, rem.map ULift.up)
  have hstep_c := Computability.natIter_invariant_and_bitCost_le F mc
    (s := .prod (.list (.list .poly)) (.list .bool)) r (7 + 2 * m + B_c)
    (([], cs.map ULift.up) : Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool)))
    step Inv ⟨[], cs, rfl⟩
    (fun i _ _ ⟨acc, rem, hs⟩ ↦ by
      subst hs
      have hfn : Computability.evalExpr F (step (ULift.up i) (acc, rem.map ULift.up)) =
          Computability.evalExpr F (step (ULift.up 0) (acc, rem.map ULift.up)) := by rfl
      refine ⟨⟨leafEvalRaw leafProg lf (rem.take m) :: acc, rem.drop m,
        hfn.trans (hstep_ev acc rem)⟩, ?_⟩
      have hc := bitCostExpr_prog mc leafProg.body (R := F) (lf, rem.take m)
      rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
        at hc
      have hbc := hCost (rem.take m)
      dsimp only [step, sliceStepExpr]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_listTake, evalExpr_listTake,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, show (ULift.up.{u} m).down = m from rfl, ← List.map_take,
        show ((lf.1, ULift.up lf.2), (rem.take m).map ULift.up) =
          ((lf.1, Equiv.ulift.symm lf.2),
            Computability.AlgType.toSem (R := F) (t := .list .bool) (rem.take m)) from rfl,
        hc, bitCostExpr_letBind, bitCostExpr_cons, bitCostExpr_letBind,
        bitCostExpr_listDrop, bitCostExpr_pair]
      dsimp only
      have h1 : min m (rem.map ULift.up).length ≤ m := min_le_left _ _
      omega)
  exact hstep_c.2.trans_eq (by ring)

private lemma leafAmplifyStep_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {n B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (lf : F[X] × ℕ) (hd : 1 ≤ lf.1.natDegree)
    (hdn : lf.1.natDegree ≤ n) (hm : leafProg.numCoins.eval F lf ≤ lf.1.natDegree * B)
    (hm_c : leafProg.numCoins.bitCost F mc lf ≤ lf.1.natDegree * B)
    (hCost : ∀ cs : List Bool, leafProg.body.bitCost F mc (lf, cs) ≤ lf.1.natDegree * B)
    (hDeg : ∀ cs : List Bool, ∀ p ∈ leafProg.body.eval F (lf, cs),
      p.natDegree ≤ lf.1.natDegree + leafProg.body.bitCost F mc (lf, cs))
    (lvsRev : List (List F[X])) (cs : List Bool) :
    let R := 6 * Computability.bitLen n + 17
    let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
      fun x ↦ (x.1, ULift.up x.2)
    let out := recurLeafFold leafProg R (lvsRev, cs) lf
    Computability.evalExpr F (leafAmplifyStepExpr leafProg (ULift.up R) (lvsRev, cs.map ULift.up)
        (toSemLeaf lf)) =
      (out.1, out.2.map ULift.up) ∧
    IsSanitizedCand lf.1.natDegree out.1.head! ∧
    Computability.bitCostExpr F mc (leafAmplifyStepExpr leafProg (ULift.up R)
        (lvsRev, cs.map ULift.up) (toSemLeaf lf)) ≤
      43200 * lf.1.natDegree * (Computability.bitLen n) ^ 2 * B *
        Computability.bitLen (Fintype.card F) := by
  intro R toSemLeaf
  set d := lf.1.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set m := leafProg.numCoins.eval F lf; set bN := Computability.bitLen n
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hbN_pos : 1 ≤ bN := Computability.bitLen_pos n
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  have hm_ev := evalExpr_prog leafProg.numCoins (R := F) (β := ℕ) lf
  have hm_bc := bitCostExpr_prog mc leafProg.numCoins (R := F) lf
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
    at hm_ev hm_bc
  obtain ⟨hsi_ev, hsi_c⟩ := sliceIter_spec mc leafProg lf hCost R cs
  set pSlices := collectSlices (leafEvalRaw leafProg lf) m R ([], cs)
  set cands := pSlices.1
  have hcands_len : cands.length = R := by
    simpa [cands, pSlices] using length_collectSlices_fst (leafEvalRaw leafProg lf) m R [] cs
  have hcands_M : ∀ L ∈ cands, ∀ p ∈ L, p.natDegree ≤ d + d * B := fun L hL p hp ↦ by
    rcases mem_collectSlices_fst (leafEvalRaw leafProg lf) m R [] cs hL with hnil | ⟨s, rfl⟩
    · simp at hnil
    · exact (hDeg s p hp).trans (Nat.add_le_add_left (hCost s) d)
  obtain ⟨hbm_san, hbm_c⟩ := boyerMooreProg_isSanitized_and_bitCost_le mc cands hd hcands_M
  have hbm_ev := evalExpr_prog boyerMooreProg (R := F) (β := List F[X]) (cands, (d, 0))
  have hbm_bc := bitCostExpr_prog mc boyerMooreProg (R := F) (cands, (d, 0))
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_nat] at hbm_ev hbm_bc
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [leafAmplifyStepExpr, recurLeafFold, toSemLeaf]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, show (lf.1, ULift.up lf.2) = (lf.1, Equiv.ulift.symm lf.2) from rfl,
      hm_ev, evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_pair, evalExpr_letBind]
    dsimp only [Prod.fst, Prod.snd]
    rw [show (Equiv.ulift.symm m : ULift.{u} ℕ) = ULift.up m from rfl,
      show (Equiv.ulift.symm lf.2 : ULift.{u} ℕ) = ULift.up lf.2 from rfl, hsi_ev,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_polyDeg,
      evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, evalExpr_pair, evalExpr_letBind,
      show (pSlices.1, (ULift.up.{u} d, ULift.up.{u} 0)) =
        (Computability.AlgType.toSem (R := F) (t := .list (.list .poly)) cands,
          (Equiv.ulift.symm d, Equiv.ulift.symm 0)) from by
        rw [(toSem_list_list_poly cands).1]; rfl,
      hbm_ev, (toSem_list_poly _).1, evalExpr_letBind, evalExpr_cons, evalExpr_pair]
  · exact hbm_san
  · dsimp only [leafAmplifyStepExpr, toSemLeaf]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, show (lf.1, ULift.up lf.2) = (lf.1, Equiv.ulift.symm lf.2) from rfl,
      hm_bc, hm_ev, bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind]
    dsimp only [Prod.fst, Prod.snd]
    rw [show (Equiv.ulift.symm m : ULift.{u} ℕ) = ULift.up m from rfl,
      show (Equiv.ulift.symm lf.2 : ULift.{u} ℕ) = ULift.up lf.2 from rfl, hsi_ev,
      bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind,
      show (pSlices.1, (ULift.up.{u} d, ULift.up.{u} 0)) =
        (Computability.AlgType.toSem (R := F) (t := .list (.list .poly)) cands,
          (Equiv.ulift.symm d, Equiv.ulift.symm 0)) from by
        rw [(toSem_list_list_poly cands).1]; rfl,
      hbm_bc, hbm_ev, (toSem_list_poly _).1,
      bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons, bitCostExpr_pair,
      Computability.bitLen_zero, hcard_q]
    have hR_ub : R ≤ 23 * bN := by dsimp [R]; omega
    have hbN_le_n : bN ≤ n := bitLen_le_self hn
    have hlt_pow : d + R + 1 < 2 ^ (bN + 5) := by
      have hn_lt : n < 2 ^ bN := bitLen_lt_two_pow n
      rw [pow_add, show 2 ^ 5 = 32 by decide]; omega
    have hbd_len : Computability.bitLen (d + R + 1) ≤ 6 * bN :=
      (bitLen_le_of_lt_two_pow (by omega) hlt_pow).trans (by omega)
    have hbm_ub : boyerMooreProg.bitCost F mc (cands, (d, 0)) ≤
        42840 * d * bN ^ 2 * B * qBits := by
      have h1 : cands.length + 1 ≤ 24 * bN := by omega
      have h2 : d + (d + d * B) ≤ 3 * (d * B) := by nlinarith
      have h3 : Computability.bitLen (d + cands.length + 1) + qBits ≤ 7 * (bN * qBits) := by
        rw [hcands_len]
        have hbn_le : bN ≤ bN * qBits := Nat.le_mul_of_pos_right bN hq_pos
        have hq_le : qBits ≤ bN * qBits := Nat.le_mul_of_pos_left qBits hbN_pos
        omega
      calc boyerMooreProg.bitCost F mc (cands, (d, 0))
          ≤ 85 * (cands.length + 1) * (d + (d + d * B)) *
              (Computability.bitLen (d + cands.length + 1) + qBits) := hbm_c
        _ ≤ 85 * (24 * bN) * (3 * (d * B)) * (7 * (bN * qBits)) := by gcongr
        _ = 42840 * d * bN ^ 2 * B * qBits := by ring
    have hdeg_d : Computability.degSize lf.1 * qBits ≤ 2 * (d * qBits) := by
      rw [Computability.degSize_def]; nlinarith
    have hsi_ub : Computability.bitCostExpr F mc (.natIter (ULift.up R) (([], cs.map ULift.up) :
        Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool)))
        (fun _ s ↦ sliceStepExpr leafProg (lf.1, ULift.up lf.2) (ULift.up m) s)) ≤
        1 + 253 * (d * bN * B) := by
      have h1 : 8 + 2 * m + d * B ≤ 11 * (d * B) := by nlinarith
      have h2 : R * (8 + 2 * m + d * B) ≤ (23 * bN) * (11 * (d * B)) :=
        Nat.mul_le_mul hR_ub h1
      exact hsi_c.trans (Nat.add_le_add_left (h2.trans_eq (by ring)) 1)
    set U_step := d * bN ^ 2 * B * qBits
    have hU_ge : 1 ≤ U_step :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (pow_pos hbN_pos 2)) hB) hq_pos
    have hd_q : d * qBits ≤ U_step := by
      dsimp [U_step]
      exact (Nat.le_mul_of_pos_right (d * qBits) (Nat.mul_pos (pow_pos hbN_pos 2) hB)).trans_eq
        (by ring)
    have hd_B : d * B ≤ U_step := by
      dsimp [U_step]
      exact (Nat.le_mul_of_pos_right (d * B) (Nat.mul_pos (pow_pos hbN_pos 2) hq_pos)).trans_eq
        (by ring)
    have hdbB : d * bN * B ≤ U_step := by
      have hb1 : bN ≤ bN ^ 2 := le_self_pow₀ hbN_pos (by decide)
      dsimp [U_step]
      calc d * bN * B ≤ d * bN ^ 2 * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left d hb1)
        _ ≤ d * bN ^ 2 * B * qBits := Nat.le_mul_of_pos_right _ hq_pos
    have hbm_u : boyerMooreProg.bitCost F mc (cands, (d, 0)) ≤ 42840 * U_step :=
      hbm_ub.trans_eq (by dsimp [U_step]; ring)
    have hsi_u : Computability.bitCostExpr F mc (.natIter (ULift.up R) (([], cs.map ULift.up) :
        Computability.ValTy.Sem F (.prod (.list (.list .poly)) (.list .bool)))
        (fun _ s ↦ sliceStepExpr leafProg (lf.1, ULift.up lf.2) (ULift.up m) s)) ≤
        1 + 253 * U_step :=
      hsi_ub.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 253 hdbB) 1)
    have hmc_u : leafProg.numCoins.bitCost F mc lf ≤ U_step := hm_c.trans hd_B
    have hdeg_u : Computability.degSize lf.1 * qBits ≤ 2 * U_step :=
      hdeg_d.trans (Nat.mul_le_mul_left 2 hd_q)
    have hmul43200 : 43200 * d * bN ^ 2 * B * qBits = 43200 * U_step := by dsimp [U_step]; ring
    rw [hmul43200]
    linarith only [hmc_u, hsi_u, hbm_u, hdeg_u, hU_ge]

private lemma leafAmplify_fold_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {n B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    let R := 6 * Computability.bitLen n + 17
    let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
      fun x ↦ (x.1, ULift.up x.2)
    ∀ (xs : List (F[X] × ℕ)) (acc : List (List F[X])) (cs : List Bool),
      (∀ lf ∈ xs, 1 ≤ lf.1.natDegree ∧ lf.1.natDegree ≤ n ∧
        leafProg.numCoins.eval F lf ≤ lf.1.natDegree * B ∧
        leafProg.numCoins.bitCost F mc lf ≤ lf.1.natDegree * B ∧
        (∀ cs' : List Bool, leafProg.body.bitCost F mc (lf, cs') ≤ lf.1.natDegree * B) ∧
        (∀ cs' : List Bool, ∀ p ∈ leafProg.body.eval F (lf, cs'),
          p.natDegree ≤ lf.1.natDegree + leafProg.body.bitCost F mc (lf, cs'))) →
      let fin := xs.foldl (recurLeafFold leafProg R) (acc, cs)
      Computability.evalExpr F (.listFoldl (a := .prod .poly .nat) (xs.map toSemLeaf)
          (acc, cs.map ULift.up) (leafAmplifyStepExpr leafProg (ULift.up R))) =
        (fin.1, fin.2.map ULift.up) ∧
      fin.1.length = acc.length + xs.length ∧
      (fin.1.map List.length).sum =
        (acc.map List.length).sum + (xs.map (fun lf ↦ lf.1.natDegree)).sum ∧
      (fin.1.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤
        (acc.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum +
          (xs.map (fun lf ↦ lf.1.natDegree)).sum ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .prod .poly .nat) (xs.map toSemLeaf)
          (acc, cs.map ULift.up) (leafAmplifyStepExpr leafProg (ULift.up R))) ≤
        1 + xs.length + (xs.map (fun lf ↦ lf.1.natDegree)).sum *
          (43200 * (Computability.bitLen n) ^ 2 * B * Computability.bitLen (Fintype.card F)) := by
  intro R toSemLeaf xs; induction xs with
  | nil =>
    intro acc cs _; refine ⟨rfl, by simp, by simp, by simp,
      by rw [List.map_nil, bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
  | cons lf tl ih =>
    intro acc cs hxs
    obtain ⟨hd, hdn, hm, hmc, hc, hdeg⟩ := hxs lf List.mem_cons_self
    obtain ⟨hs_ev, hs_san, hs_c⟩ :=
      leafAmplifyStep_spec mc leafProg hn hB lf hd hdn hm hmc hc hdeg acc cs
    set st1 := recurLeafFold leafProg R (acc, cs) lf
    obtain ⟨ih_ev, ih_len, ih_suml, ih_sumd, ih_c⟩ :=
      ih st1.1 st1.2 (fun x hx ↦ hxs x (List.mem_cons_of_mem lf hx))
    have hs_san' : st1.1.length = acc.length + 1 ∧
        (st1.1.map List.length).sum = (acc.map List.length).sum + lf.1.natDegree ∧
        (st1.1.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤
          (acc.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum + lf.1.natDegree := by
      rcases hs_san with ⟨hl, hs⟩; dsimp [st1, recurLeafFold] at hl hs ⊢
      refine ⟨by simp, by simp [hl]; ring, by simp; omega⟩
    have hs_ev' : Computability.evalExpr F (leafAmplifyStepExpr leafProg (ULift.up R)
        (acc, cs.map ULift.up) (toSemLeaf lf)) = (st1.1, st1.2.map ULift.up) := hs_ev
    have hst1_eta : recurLeafFold leafProg R (acc, cs) lf = (st1.1, st1.2) := by ext <;> rfl
    refine ⟨?_,
      by rw [List.foldl_cons, hst1_eta, List.length_cons, ih_len, hs_san'.1]; ring,
      by rw [List.foldl_cons, hst1_eta, List.map_cons, List.sum_cons, ih_suml, hs_san'.2.1]; ring,
      by rw [List.foldl_cons, hst1_eta, List.map_cons, List.sum_cons]
         exact ih_sumd.trans (by linarith [hs_san'.2.2]), ?_⟩
    · rw [List.map_cons, evalExpr_listFoldl, List.foldl_cons, hs_ev', ← evalExpr_listFoldl]
      simpa only [List.foldl_cons] using ih_ev
    · rw [List.map_cons, bitCostExpr_listFoldl, listFoldlCost_cons, hs_ev']
      rw [bitCostExpr_listFoldl] at ih_c
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      set U := 43200 * (Computability.bitLen n) ^ 2 * B * Computability.bitLen (Fintype.card F)
      have hs_c' : Computability.bitCostExpr F mc (leafAmplifyStepExpr leafProg (ULift.up R)
          (acc, cs.map ULift.up) (toSemLeaf lf)) ≤ lf.1.natDegree * U :=
        hs_c.trans_eq (by dsimp [U]; ring)
      rw [show (lf.1.natDegree + (tl.map (fun lf ↦ lf.1.natDegree)).sum) * U =
          lf.1.natDegree * U + (tl.map (fun lf ↦ lf.1.natDegree)).sum * U by ring]
      generalize Computability.bitCostExpr F mc (leafAmplifyStepExpr leafProg (ULift.up R)
          (acc, cs.map ULift.up) (toSemLeaf lf)) = c_hd at hs_c' ⊢
      generalize Computability.listFoldlCost (tl.map toSemLeaf) (st1.1, st1.2.map ULift.up)
          (fun a x ↦ Computability.evalExpr F (leafAmplifyStepExpr leafProg (ULift.up R) a x))
          (fun a x ↦
            Computability.bitCostExpr F mc (leafAmplifyStepExpr leafProg (ULift.up R) a x)) = c_tl
        at ih_c ⊢
      omega

private lemma list_sum_map_le_mul_sum {α : Type*} (xs : List α) (w : α → ℕ) (v : α → ℕ)
    (B : ℕ) (h : ∀ x ∈ xs, w x ≤ v x * B) :
    (xs.map w).sum ≤ (xs.map v).sum * B := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma recurSplitProg_body_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hn : 1 ≤ f.natDegree) (hf_dvd : f ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B)
    (hLeafCoins : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → leafProg.numCoins.eval F (h, i) ≤ h.natDegree * B)
    (hLeafCoinsCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree →
      h.natDegree ≤ f.natDegree → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.numCoins.bitCost F mc (h, i) ≤ h.natDegree * B)
    (hLeafCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool,
      leafProg.body.bitCost F mc ((h, i), cs) ≤ h.natDegree * B)
    (hLeafDeg : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool, ∀ p ∈ leafProg.body.eval F ((h, i), cs),
      p.natDegree ≤ h.natDegree + leafProg.body.bitCost F mc ((h, i), cs))
    (cs : List Bool) :
    let leaves := (worklistSplitProg intervalProg).eval F (f, k)
    let R := 6 * Computability.bitLen f.natDegree + 17
    let leafDdfs := (leaves.foldl (recurLeafFold leafProg R) ([], cs)).1.reverse
    (recurSplitProg intervalProg leafProg).body.eval F ((f, k), cs) =
      (scatterAll f.natDegree leafDdfs).map List.prod ∧
    (recurSplitProg intervalProg leafProg).numCoins.bitCost F mc (f, k) +
        (recurSplitProg intervalProg leafProg).body.bitCost F mc ((f, k), cs) ≤
      131072 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
        (Computability.bitLen k + 1) ^ 3 * B * (Computability.bitLen (Fintype.card F)) ^ 2 := by
  intro leaves R leafDdfs
  set n := f.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set bN := Computability.bitLen n; set K := Computability.bitLen k
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hbN_pos : 1 ≤ bN := Computability.bitLen_pos n
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  obtain ⟨hlvs_v, _, hlvs_len, hlvs_sum, hw_cost⟩ :=
    worklistSplitProg_spec mc g intervalProg hk hB hf_mon hf_sq hn hf_dvd hIntEval hIntCost
  have hxs_prop : ∀ lf ∈ leaves, 1 ≤ lf.1.natDegree ∧ lf.1.natDegree ≤ n ∧
      leafProg.numCoins.eval F lf ≤ lf.1.natDegree * B ∧
      leafProg.numCoins.bitCost F mc lf ≤ lf.1.natDegree * B ∧
      (∀ cs' : List Bool, leafProg.body.bitCost F mc (lf, cs') ≤ lf.1.natDegree * B) ∧
      (∀ cs' : List Bool, ∀ p ∈ leafProg.body.eval F (lf, cs'),
        p.natDegree ≤ lf.1.natDegree + leafProg.body.bitCost F mc (lf, cs')) := by
    intro lf hlf
    obtain ⟨hm, hsq, hd1, hi1, hik, _⟩ := hlvs_v lf hlf
    have hdn : lf.1.natDegree ≤ n :=
      (List.le_sum_of_mem (List.mem_map_of_mem hlf)).trans hlvs_sum.le
    exact ⟨hd1, hdn, hLeafCoins lf.1 hm hsq hd1 hdn lf.2 hi1 hik,
      hLeafCoinsCost lf.1 hm hsq hd1 hdn lf.2 hi1 hik,
      hLeafCost lf.1 hm hsq hd1 hdn lf.2 hi1 hik,
      hLeafDeg lf.1 hm hsq hd1 hdn lf.2 hi1 hik⟩
  obtain ⟨hfold_ev, hfold_len, hfold_suml, hfold_sumd, hfold_c⟩ :=
    leafAmplify_fold_spec mc leafProg hn hB leaves [] cs hxs_prop
  simp only [List.length_nil, zero_add, List.map_nil, List.sum_nil]
    at hfold_len hfold_suml hfold_sumd
  have hld_len : leafDdfs.length ≤ n := by rw [List.length_reverse, hfold_len]; exact hlvs_len
  have hld_suml : (leafDdfs.map List.length).sum ≤ n := by
    dsimp only [leafDdfs]; rw [List.map_reverse, List.sum_reverse, hfold_suml, hlvs_sum]
  have hld_sumd : (leafDdfs.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤ n := by
    dsimp only [leafDdfs]; rw [List.map_reverse, List.sum_reverse]
    exact hfold_sumd.trans hlvs_sum.le
  obtain ⟨hbk_ev, hbk_c⟩ := bucketGroupProg_spec mc leafDdfs hn hld_len hld_suml hld_sumd
  have hw_ev := evalExpr_prog (worklistSplitProg intervalProg) (R := F)
    (β := List (F[X] × ℕ)) (f, k)
  have hw_bc := bitCostExpr_prog mc (worklistSplitProg intervalProg) (R := F) (f, k)
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
    Computability.AlgType.toSem_list, Computability.listMapEquiv_apply] at hw_ev
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat] at hw_bc
  obtain ⟨hrep_ev, hrep_c⟩ := recurRepCntExpr_spec (F := F) mc hn
  have hbk_expr_ev := evalExpr_prog bucketGroupProg (R := F) (β := List F[X]) (leafDdfs, n)
  have hbk_expr_bc := bitCostExpr_prog mc bucketGroupProg (R := F) (leafDdfs, n)
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    (toSem_list_list_poly leafDdfs).1, Computability.AlgType.toSem_nat,
    (toSem_list_poly _).1] at hbk_expr_ev
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    (toSem_list_list_poly leafDdfs).1, Computability.AlgType.toSem_nat] at hbk_expr_bc
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hf_bad : ¬ ((ULift.up.{u} (decide (n = 0) || decide (k = 0))).down = true) := by
    simp [hn0, hk0]
  let toSemLeaf : (F[X] × ℕ) → Computability.ValTy.Sem F (.prod .poly .nat) :=
    fun x ↦ (x.1, ULift.up x.2)
  have hmap_toSem : leaves.map (Computability.AlgType.toSem (R := F) (t := .prod .poly .nat)) =
      leaves.map toSemLeaf := by
    refine List.map_congr_left fun x _ ↦ ?_
    rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
    rfl
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
      toSem_list_bool, (toSem_list_poly _).2]
    dsimp only [recurSplitProg]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_polyDeg, evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natEq, evalExpr_letBind, evalExpr_natEq,
      evalExpr_letBind, evalExpr_boolOr, evalExpr_ite,
      show (Equiv.ulift.symm k : ULift.{u} ℕ).down = k from rfl,
      show (ULift.up.{u} n).down = n from rfl, show (ULift.up.{u} 0).down = 0 from rfl,
      ite_eq_right_of_eq_false _ _ (eq_false hf_bad)]
    dsimp only [recurBodyMainExpr]
    rw [evalExpr_letBind, hw_ev, evalExpr_letBind,
      show (ULift.up.{u} f.natDegree) = ULift.up n from rfl, hrep_ev, evalExpr_letBind,
      evalExpr_nil, evalExpr_letBind, evalExpr_pair, evalExpr_letBind,
      hmap_toSem,
      hfold_ev, evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_listReverse,
      evalExpr_letBind, evalExpr_pair,
      show (leafDdfs, ULift.up.{u} f.natDegree) = (leafDdfs, Equiv.ulift.symm n) from rfl,
      hbk_expr_ev]; exact hbk_ev
  · have hnc_c := recurSplitProg_numCoins_bitCost mc intervalProg leafProg hn hk
    set ncBitCost := (recurSplitProg intervalProg leafProg).numCoins.bitCost F mc (f, k)
    rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
      toSem_list_bool]
    dsimp only [recurSplitProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
      bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
      bitCostExpr_letBind, bitCostExpr_boolOr, evalExpr_boolOr, bitCostExpr_ite]
    dsimp only [Prod.fst, Prod.snd]
    have hk_down : (Equiv.ulift.symm k : ULift.{u} ℕ).down = k := rfl
    have hf_deg_ne0 : f.natDegree ≠ 0 := hn0
    have hf_bad2 : (decide (f.natDegree = 0) || decide (k = 0)) = false := by
      simp [hf_deg_ne0, hk0]
    simp only [hk_down, hf_bad2, Bool.false_eq_true, ↓reduceIte]
    dsimp only [recurBodyMainExpr]
    rw [bitCostExpr_letBind, hw_bc, hw_ev, bitCostExpr_letBind,
      show (ULift.up.{u} f.natDegree) = ULift.up n from rfl, hrep_ev,
      bitCostExpr_letBind, bitCostExpr_nil,
      evalExpr_nil, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind,
      hmap_toSem,
      hfold_ev, bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_listReverse, evalExpr_listReverse,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      show (leafDdfs, ULift.up.{u} f.natDegree) = (leafDdfs, Equiv.ulift.symm n) from rfl,
      hbk_expr_bc, Computability.bitLen_zero, hcard_q]
    set S := (leaves.map (fun lf ↦ leafProg.numCoins.eval F lf)).sum
    have hS_le : S ≤ n * B :=
      (list_sum_map_le_mul_sum leaves _ (fun lf ↦ lf.1.natDegree) B
        (fun lf hlf ↦ (hxs_prop lf hlf).2.2.1)).trans (by rw [hlvs_sum])
    have hsum_bc : (leaves.map (fun lf ↦ leafProg.numCoins.bitCost F mc lf)).sum ≤ n * B :=
      (list_sum_map_le_mul_sum leaves _ (fun lf ↦ lf.1.natDegree) B
        (fun lf hlf ↦ (hxs_prop lf hlf).2.2.2.1)).trans (by rw [hlvs_sum])
    set Unit := n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2
    have hK_pos : 1 ≤ K := Computability.bitLen_pos k
    have hK1_pos : 1 ≤ K + 1 := Nat.succ_pos K
    have hUnit_pos : 1 ≤ Unit :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn (pow_pos hbN_pos 3))
        (pow_pos hK1_pos 3)) hB) (pow_pos hq_pos 2)
    have hw_ub : (worklistSplitProg intervalProg).bitCost F mc (f, k) ≤ 90 * Unit := by
      refine hw_cost.trans ?_
      have hZ : max B (bN ^ 2 * qBits ^ 2) ≤ bN ^ 3 * B * qBits ^ 2 := by
        refine max_le ?_ ?_
        · calc B = 1 * B * 1 := by ring
            _ ≤ bN ^ 3 * B * qBits ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right B (one_le_pow₀ hbN_pos)) (one_le_pow₀ hq_pos)
        · calc bN ^ 2 * qBits ^ 2 = bN ^ 2 * 1 * qBits ^ 2 := by ring
            _ ≤ bN ^ 3 * B * qBits ^ 2 :=
                Nat.mul_le_mul_right _
                  (Nat.mul_le_mul (Nat.pow_le_pow_right hbN_pos (by decide)) hB)
      calc 90 * n * (K + 1) ^ 3 * max B (bN ^ 2 * qBits ^ 2)
          ≤ 90 * n * (K + 1) ^ 3 * (bN ^ 3 * B * qBits ^ 2) :=
            Nat.mul_le_mul_left _ hZ
        _ = 90 * Unit := by dsimp only [Unit]; ring
    have hb_S1 : Computability.bitLen (S + 1) ≤ bN + Computability.bitLen B + 1 := by
      have hS1_lt : S + 1 < 2 ^ (bN + Computability.bitLen B + 1) := by
        have h1 : n < 2 ^ bN := bitLen_lt_two_pow n
        have h2 : B < 2 ^ Computability.bitLen B := bitLen_lt_two_pow B
        have h1_ge1 : 1 ≤ 2 ^ bN := Nat.one_le_two_pow
        have h2_ge1 : 1 ≤ 2 ^ Computability.bitLen B := Nat.one_le_two_pow
        have hm_pos : 1 ≤ 2 ^ bN * 2 ^ Computability.bitLen B := Nat.mul_pos h1_ge1 h2_ge1
        have hprod : n * B + 1 ≤ 2 ^ bN * 2 ^ Computability.bitLen B := by
          nlinarith only [h1, h2, h1_ge1, h2_ge1]
        rw [pow_add, pow_add, pow_one]
        calc S + 1 ≤ n * B + 1 := Nat.add_le_add_right hS_le 1
          _ ≤ 2 ^ bN * 2 ^ Computability.bitLen B := hprod
          _ < 2 ^ bN * 2 ^ Computability.bitLen B * 2 := by linarith only [hm_pos]
      exact bitLen_le_of_lt_two_pow (Nat.succ_pos _) hS1_lt
    have hbB_sq : (Computability.bitLen B) ^ 2 ≤ 4 * B := sq_bitLen_le_four_mul hB
    have hbB_le : Computability.bitLen B ≤ B := bitLen_le_self hB
    have hnc_quad : (bN + K + Computability.bitLen (S + 1) + 5) ^ 2 ≤
        136 * bN ^ 2 * (K + 1) ^ 2 * B := by
      have h1 : bN + K + Computability.bitLen (S + 1) + 5 ≤
          bN * (K + 1) * (8 + Computability.bitLen B) := by
        have ha : 2 * bN ≤ 2 * (bN * (K + 1)) := by nlinarith only [hK_pos]
        have hb : K + 6 ≤ 6 * (bN * (K + 1)) := by nlinarith only [hbN_pos, hK_pos]
        have hc : Computability.bitLen B ≤ bN * (K + 1) * Computability.bitLen B :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hbN_pos hK1_pos)
        linarith only [hb_S1, ha, hb, hc]
      have h2 : (8 + Computability.bitLen B) ^ 2 ≤ 136 * B := by
        have hsq_exp : (8 + Computability.bitLen B) ^ 2 ≤
            128 + 2 * (Computability.bitLen B) ^ 2 := by
          have hd : 2 * (8 * Computability.bitLen B) ≤
              64 + (Computability.bitLen B) ^ 2 := by
            nlinarith only [sq_nonneg (8 - (Computability.bitLen B : ℤ))]
          nlinarith only [hd]
        linarith only [hsq_exp, hbB_sq, hB]
      calc (bN + K + Computability.bitLen (S + 1) + 5) ^ 2
          ≤ (bN * (K + 1) * (8 + Computability.bitLen B)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = bN ^ 2 * (K + 1) ^ 2 * (8 + Computability.bitLen B) ^ 2 := by ring
        _ ≤ bN ^ 2 * (K + 1) ^ 2 * (136 * B) := Nat.mul_le_mul_left _ h2
        _ = 136 * bN ^ 2 * (K + 1) ^ 2 * B := by ring
    have hbn_le3 : bN ≤ bN ^ 3 := Nat.le_self_pow (by decide) bN
    have hbn2_le3 : bN ^ 2 ≤ bN ^ 3 := Nat.pow_le_pow_right hbN_pos (by decide)
    have hk1_le3 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by decide) (K + 1)
    have hk12_le3 : (K + 1) ^ 2 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_right hK1_pos (by decide)
    have hq_le2 : qBits ≤ qBits ^ 2 := Nat.le_self_pow (by decide) qBits
    have hbn3_1 : 1 ≤ bN ^ 3 := one_le_pow₀ hbN_pos
    have hk13_1 : 1 ≤ (K + 1) ^ 3 := one_le_pow₀ hK1_pos
    have hq2_1 : 1 ≤ qBits ^ 2 := one_le_pow₀ hq_pos
    have hnc_ub : ncBitCost ≤ 27000 * Unit := by
      have h2l : 2 * (leaves.length + 1) * Computability.bitLen (S + 1) ≤ 12 * Unit := by
        have h1 : leaves.length + 1 ≤ 2 * n := by linarith only [hlvs_len, hn]
        have h2 : Computability.bitLen (S + 1) ≤ 3 * bN * B := by
          have hb_nb : bN + B + 1 ≤ 3 * (bN * B) := by nlinarith only [hbN_pos, hB]
          have h3eq : 3 * (bN * B) = 3 * bN * B := by ring
          linarith only [hb_S1, hbB_le, hb_nb, h3eq]
        have hnbB : n * bN * B ≤ Unit := by
          dsimp only [Unit]
          calc n * bN * B = n * bN * 1 * B * 1 := by ring
            _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right B (Nat.mul_le_mul
                (Nat.mul_le_mul_left n hbn_le3) hk13_1)) hq2_1
        calc 2 * (leaves.length + 1) * Computability.bitLen (S + 1)
            ≤ 2 * (2 * n) * (3 * bN * B) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
          _ = 12 * (n * bN * B) := by ring
          _ ≤ 12 * Unit := Nat.mul_le_mul_left 12 hnbB
      have h196 : 196 * (bN + K + Computability.bitLen (S + 1) + 5) ^ 2 ≤ 26656 * Unit := by
        have hle : bN ^ 2 * (K + 1) ^ 2 * B ≤ Unit := by
          dsimp only [Unit]
          calc bN ^ 2 * (K + 1) ^ 2 * B = 1 * bN ^ 2 * (K + 1) ^ 2 * B * 1 := by ring
            _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right B (Nat.mul_le_mul
                (Nat.mul_le_mul hn hbn2_le3) hk12_le3)) hq2_1
        calc 196 * (bN + K + Computability.bitLen (S + 1) + 5) ^ 2
            ≤ 196 * (136 * bN ^ 2 * (K + 1) ^ 2 * B) := Nat.mul_le_mul_left 196 hnc_quad
          _ = 26656 * (bN ^ 2 * (K + 1) ^ 2 * B) := by ring
          _ ≤ 26656 * Unit := Nat.mul_le_mul_left 26656 hle
      have hsum_u : (leaves.map (fun lf ↦ leafProg.numCoins.bitCost F mc lf)).sum ≤ Unit :=
        hsum_bc.trans (by
          dsimp only [Unit]
          calc n * B = n * 1 * 1 * B * 1 := by ring
            _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right B (Nat.mul_le_mul
                (Nat.mul_le_mul_left n hbn3_1) hk13_1)) hq2_1)
      have hnq_u : n * qBits ≤ Unit := by
        dsimp only [Unit]
        calc n * qBits = n * 1 * 1 * 1 * qBits := by ring
          _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left n hbn3_1) hk13_1) hB) hq_le2
      have hdeg_u : 2 * (n + 1) * qBits ≤ 4 * Unit := by
        calc 2 * (n + 1) * qBits ≤ 4 * (n * qBits) := by nlinarith only [hn, hq_pos]
          _ ≤ 4 * Unit := Nat.mul_le_mul_left 4 hnq_u
      exact hnc_c.trans (by linarith only [hw_ub, hsum_u, h2l, h196, hdeg_u])
    have hl_u : leaves.length ≤ Unit := hlvs_len.trans (by
      dsimp only [Unit]
      calc n = n * 1 * 1 * 1 * 1 := by ring
        _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left n hbn3_1) hk13_1) hB) hq2_1)
    have hfold_ub : Computability.bitCostExpr F mc (.listFoldl (a := .prod .poly .nat)
        (leaves.map toSemLeaf) ([], cs.map ULift.up)
        (leafAmplifyStepExpr leafProg (ULift.up R))) ≤ 43202 * Unit := by
      have h1 : n * (43200 * bN ^ 2 * B * qBits) ≤ 43200 * Unit := by
        dsimp only [Unit]
        calc n * (43200 * bN ^ 2 * B * qBits) = 43200 * (n * bN ^ 2 * 1 * B * qBits) := by ring
          _ ≤ 43200 * (n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2) :=
            Nat.mul_le_mul_left 43200 (Nat.mul_le_mul (Nat.mul_le_mul_right B
              (Nat.mul_le_mul (Nat.mul_le_mul_left n hbn2_le3) hk13_1)) hq_le2)
      have h2 : 1 + leaves.length ≤ 2 * Unit := by linarith only [hl_u, hUnit_pos]
      exact hfold_c.trans (by rw [hlvs_sum]; linarith only [h1, h2])
    have hbk_ub : bucketGroupProg.bitCost F mc (leafDdfs, n) ≤ 55350 * Unit := by
      have hbn2 : Computability.bitLen (2 * n + 1) ≤ 3 * bN := by
        have hlt : 2 * n + 1 < 2 ^ (bN + 2) := by
          have hn2 : n < 2 ^ bN := bitLen_lt_two_pow n
          rw [pow_add, show 2 ^ 2 = 4 by decide]; linarith only [hn2]
        exact (bitLen_le_of_lt_two_pow (Nat.succ_pos _) hlt).trans (by linarith only [hbN_pos])
      calc bucketGroupProg.bitCost F mc (leafDdfs, n)
          ≤ 2050 * n * (Computability.bitLen (2 * n + 1)) ^ 3 * qBits ^ 2 := hbk_c
        _ ≤ 2050 * n * (3 * bN) ^ 3 * qBits ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbn2 3))
        _ = 55350 * (n * bN ^ 3 * 1 * 1 * qBits ^ 2) := by ring
        _ ≤ 55350 * Unit := by
          dsimp only [Unit]
          exact Nat.mul_le_mul_left 55350 (Nat.mul_le_mul_right (qBits ^ 2)
            (Nat.mul_le_mul (Nat.mul_le_mul_left (n * bN ^ 3) hk13_1) hB))
    have hrep_u : Computability.bitCostExpr F mc (recurRepCntExpr (ULift.up n)) ≤ 42 * Unit := by
      refine hrep_c.trans ?_
      dsimp only [Unit]
      calc 42 * bN ^ 2 = 42 * (1 * bN ^ 2 * 1 * 1 * 1) := by ring
        _ ≤ 42 * (n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2) :=
          Nat.mul_le_mul_left 42 (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul hn hbn2_le3) hk13_1) hB) hq2_1)
    have hdeg_f : Computability.degSize f * qBits ≤ 2 * Unit := by
      rw [Computability.degSize_def]
      have hnq_u : n * qBits ≤ Unit := by
        dsimp only [Unit]
        calc n * qBits = n * 1 * 1 * 1 * qBits := by ring
          _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left n hbn3_1) hk13_1) hB) hq_le2
      calc (f.natDegree + 1) * qBits ≤ 2 * (n * qBits) := by
            change (n + 1) * qBits ≤ 2 * (n * qBits); nlinarith only [hn, hq_pos]
        _ ≤ 2 * Unit := Nat.mul_le_mul_left 2 hnq_u
    have hrest : 12 + max bN 1 + max K 1 +
        ((leaves.foldl (recurLeafFold leafProg R) ([], cs)).1.length + 1) ≤ 16 * Unit := by
      have hrl : (leaves.foldl (recurLeafFold leafProg R) ([], cs)).1.length = leaves.length :=
        hfold_len
      have hbN_u : bN ≤ Unit := by
        dsimp only [Unit]
        calc bN = 1 * bN * 1 * 1 * 1 := by ring
          _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hn hbn_le3) hk13_1) hB) hq2_1
      have hK_u : K ≤ Unit := by
        dsimp only [Unit]
        calc K ≤ K + 1 := Nat.le_succ K
          _ = 1 * 1 * (K + 1) * 1 * 1 := by ring
          _ ≤ n * bN ^ 3 * (K + 1) ^ 3 * B * qBits ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hn hbn3_1) hk1_le3) hB) hq2_1
      rw [hrl, max_eq_left hbN_pos, max_eq_left hK_pos]
      linarith only [hUnit_pos, hbN_u, hK_u, hl_u]
    rw [show 131072 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
        (Computability.bitLen k + 1) ^ 3 * B * (Computability.bitLen (Fintype.card F)) ^ 2 =
        131072 * Unit by dsimp only [Unit, n, bN, K, qBits]; ring]
    linarith only [hnc_ub, hdeg_f, hw_ub, hrep_u, hfold_ub, hbk_ub, hrest, hUnit_pos]

private lemma succeedsWithProb_of_bad_card_le {F : Type u} [Field F]
    {s t : Computability.ValTy} (P : Computability.RandAlgProg.{u} s t)
    {α : Type*} {β : Type*} [Computability.AlgType F s α] [Computability.AlgType F t β]
    (x : α) (good : β → Prop) [DecidablePred (fun c : Fin (P.numCoins.eval F x) → Bool ↦
      good (P.evalWithCoins F x c))]
    (hbad : ((Finset.univ.filter fun c : Fin (P.numCoins.eval F x) → Bool ↦
        ¬ good (P.evalWithCoins F x c)).card : ℝ) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (P.numCoins.eval F x : ℕ)) :
    P.succeedsWithProb F x good (3 / 4) := by
  rw [randAlgProg_succeedsWithProb_eq]
  set N : ℕ := P.numCoins.eval F x
  let G : (Fin N → Bool) → Prop := fun c ↦ good (P.evalWithCoins F x c)
  have hsc : P.successCount F x good = (Finset.univ.filter G).card := by
    rw [randAlgProg_successCount_eq]
    congr 1; ext c; simp [G]
  rw [hsc]
  have huniv : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by simp
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N → Bool))) G).trans huniv
  have hcast : ((Finset.univ.filter G).card : ℝ) +
      ((Finset.univ.filter fun c ↦ ¬ G c).card : ℝ) = (2 : ℝ) ^ N := by exact_mod_cast hpart
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
  have hgood_ge : (7 / 8 : ℝ) * (2 : ℝ) ^ N ≤ ((Finset.univ.filter G).card : ℝ) := by
    linarith only [hcast, hbad]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8) hpow0).trans hgood_ge

/-- Theorem 2.1 (`\label{recur-split}`, `f ∣ ∏ g_i` form): given deterministic interval splitting
`intervalProg` and randomized leaf distinct-degree factoring `leafProg` meeting the per-degree step
cost bound `B` and success probability `≥ 3 / 4`, `recurSplitProg intervalProg leafProg` outputs
`distinctDegreeFactors f` (satisfying `IsDistinctDegreeFactorization f`) with probability `≥ 3 / 4`
and worst-case dynamic bit cost `≤ 131072 * n * (bitLen n)^3 * (bitLen k + 1)^3 * B * qBits^2`. -/
theorem recursive_splitting_ddf_of_dvd {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hn : 1 ≤ f.natDegree) (hf_dvd : f ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B)
    (hLeafProb : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.succeedsWithProb F (h, i)
        (· = distinctDegreeFactors (Computability.monicGcd h (g i))) (3 / 4))
    (hLeafCoins : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → leafProg.numCoins.eval F (h, i) ≤ h.natDegree * B)
    (hLeafCoinsCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree →
      h.natDegree ≤ f.natDegree → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.numCoins.bitCost F mc (h, i) ≤ h.natDegree * B)
    (hLeafCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool,
      leafProg.body.bitCost F mc ((h, i), cs) ≤ h.natDegree * B)
    (hLeafDeg : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool, ∀ p ∈ leafProg.body.eval F ((h, i), cs),
      p.natDegree ≤ h.natDegree + leafProg.body.bitCost F mc ((h, i), cs)) :
    (recurSplitProg intervalProg leafProg).succeedsWithProb F (f, k)
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((recurSplitProg intervalProg leafProg).numCoins.eval F (f, k)) → Bool,
        (recurSplitProg intervalProg leafProg).bitCostWithCoins F mc (f, k) coins ≤
          131072 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
            (Computability.bitLen k + 1) ^ 3 * B * (Computability.bitLen (Fintype.card F)) ^ 2 := by
  classical
  let m : F[X] × ℕ → ℕ := fun lf ↦ leafProg.numCoins.eval F lf
  obtain ⟨hlvs_v, hlvs_prod, hlvs_len, hlvs_sum, _⟩ :=
    worklistSplitProg_spec mc g intervalProg hk hB hf_mon hf_sq hn hf_dvd hIntEval hIntCost
  have hnc_eq : (recurSplitProg intervalProg leafProg).numCoins.eval F (f, k) =
      (6 * Computability.bitLen f.natDegree + 17) *
        (((worklistSplitProg intervalProg).eval F (f, k)).map m).sum :=
    recurSplitProg_numCoins_eval intervalProg leafProg hn hk
  have hcost_all :
      ∀ coins : Fin ((recurSplitProg intervalProg leafProg).numCoins.eval F (f, k)) → Bool,
        (recurSplitProg intervalProg leafProg).bitCostWithCoins F mc (f, k) coins ≤
          131072 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
            (Computability.bitLen k + 1) ^ 3 * B *
              (Computability.bitLen (Fintype.card F)) ^ 2 := fun coins ↦ by
    rw [randAlgProg_bitCostWithCoins_eq]
    exact (recurSplitProg_body_spec mc g intervalProg leafProg hk hB hf_mon hf_sq hn hf_dvd
      hIntEval hIntCost hLeafCoins hLeafCoinsCost hLeafCost hLeafDeg (List.ofFn coins)).2
  have hev_body : ∀ cs : List Bool,
      (recurSplitProg intervalProg leafProg).body.eval F ((f, k), cs) =
        (scatterAll f.natDegree ((((worklistSplitProg intervalProg).eval F (f, k)).foldl
          (recurLeafFold leafProg (6 * Computability.bitLen f.natDegree + 17))
          ([], cs)).1.reverse)).map List.prod :=
    fun cs ↦ (recurSplitProg_body_spec mc g intervalProg leafProg hk hB hf_mon hf_sq hn hf_dvd
      hIntEval hIntCost hLeafCoins hLeafCoinsCost hLeafCost hLeafDeg cs).1
  generalize (recurSplitProg intervalProg leafProg) = P at hnc_eq hcost_all hev_body ⊢
  generalize (worklistSplitProg intervalProg).eval F (f, k) = leaves
    at hlvs_v hlvs_prod hlvs_len hlvs_sum hnc_eq hev_body
  set n := f.natDegree
  set R := 6 * Computability.bitLen n + 17
  refine ⟨?_, hcost_all⟩
  have hbad_tail : ∀ (xs : List (F[X] × ℕ)),
      (∀ lf ∈ xs, ValidLeaf g k lf ∧ lf.1.natDegree ≤ n) →
      ((Finset.univ.filter fun c : Fin (R * (xs.map m).sum) → Bool ↦
          (xs.foldl (recurLeafFold leafProg R) ([], List.ofFn c)).1.reverse ≠
            xs.map (fun lf ↦ distinctDegreeFactors lf.1)).card : ℝ) ≤
        ((xs.length : ℝ) / (8 * (n : ℝ))) * (2 : ℝ) ^ (R * (xs.map m).sum) := by
    intro xs; induction xs with
    | nil => intro _; simp [List.foldl_nil, List.reverse_nil]
    | cons lf tl ih =>
      intro hxs
      obtain ⟨⟨hm_lf, hsq_lf, hd1_lf, hi1_lf, hik_lf, hdvd_lf⟩, hdn_lf⟩ :=
        hxs lf List.mem_cons_self
      have iht := ih fun y hy ↦ hxs y (List.mem_cons_of_mem lf hy)
      have hgcd_lf : Computability.monicGcd lf.1 (g lf.2) = lf.1 :=
        Polynomial.eq_of_monic_of_associated (Computability.monic_monicGcd (Or.inl hm_lf.ne_zero))
          hm_lf (associated_of_dvd_dvd (Computability.monicGcd_dvd_left _ _)
            (Computability.dvd_monicGcd dvd_rfl hdvd_lf))
      have hprob_lf := hLeafProb lf.1 hm_lf hsq_lf hd1_lf hdn_lf lf.2 hi1_lf hik_lf
      rw [randAlgProg_succeedsWithProb_eq, hgcd_lf, randAlgProg_successCount_eq] at hprob_lf
      have hgood_lf : (3 / 4 : ℝ) * (2 : ℝ) ^ m lf ≤
          ((Finset.univ.filter fun c : Fin (m lf) → Bool ↦
            Computability.propBool (leafEvalRaw leafProg lf (List.ofFn c) =
              distinctDegreeFactors lf.1) = true).card : ℝ) := by
        convert hprob_lf using 3; ext c; simp [leafEvalRaw, randAlgProg_evalWithCoins_eq]
      have hboost := majority_boost_prob (leafEvalRaw leafProg lf)
        (distinctDegreeFactors lf.1) (m lf) n hn hgood_lf
      set S_hd := R * m lf; set S_tl := R * (tl.map m).sum
      let GoodHd : (Fin S_hd → Bool) → Prop := fun c ↦
        R < 2 * ((collectSlices (leafEvalRaw leafProg lf) (m lf) R ([], List.ofFn c)).1.filter
          (fun x ↦ Computability.propBool (x = distinctDegreeFactors lf.1))).length
      have hbad_hd_card : ((Finset.univ.filter fun c : Fin S_hd → Bool ↦ ¬ GoodHd c).card : ℝ) ≤
          (1 / (8 * (n : ℝ))) * (2 : ℝ) ^ S_hd := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin S_hd → Bool))) GoodHd
        have hcast : ((Finset.univ.filter GoodHd).card : ℝ) +
            ((Finset.univ.filter fun c ↦ ¬ GoodHd c).card : ℝ) = (2 : ℝ) ^ S_hd := by
          exact_mod_cast hpart.trans (by simp)
        change (1 - 1 / (8 * (n : ℝ))) * (2 : ℝ) ^ S_hd ≤
          ((Finset.univ.filter GoodHd).card : ℝ) at hboost
        linarith only [hcast, hboost]
      have hgood_bm : ∀ c : Fin S_hd → Bool, GoodHd c →
          leafMajorityAns leafProg R lf (List.ofFn c) = distinctDegreeFactors lf.1 := fun c hc ↦ by
        set cands := (collectSlices (leafEvalRaw leafProg lf) (m lf) R ([], List.ofFn c)).1
        have hlen_cands : cands.length = R := by
          simpa [cands] using length_collectSlices_fst (leafEvalRaw leafProg lf) (m lf) R [] _
        have hM_cands : ∀ L ∈ cands, ∀ p ∈ L, p.natDegree ≤ lf.1.natDegree + lf.1.natDegree * B :=
          fun L hL p hp ↦ by
            rcases mem_collectSlices_fst (leafEvalRaw leafProg lf) (m lf) R [] _ hL with
              hnil | ⟨s, rfl⟩
            · simp at hnil
            · exact (hLeafDeg lf.1 hm_lf hsq_lf hd1_lf hdn_lf lf.2 hi1_lf hik_lf s p hp).trans
                (Nat.add_le_add_left (hLeafCost lf.1 hm_lf hsq_lf hd1_lf hdn_lf lf.2 hi1_lf hik_lf
                  s) _)
        exact (boyerMooreProg_spec mc cands hd1_lf hM_cands (distinctDegreeFactors lf.1)
          (isSanitizedCand_distinctDegreeFactors hm_lf hsq_lf) (by rw [hlen_cands]; exact hc)).1
      have heq_len : S_hd + S_tl = R * ((lf :: tl).map m).sum := by
        simp only [S_hd, S_tl, List.map_cons, List.sum_cons, mul_add]
      let e : (Fin (R * ((lf :: tl).map m).sum) → Bool) ≃
          (Fin S_hd → Bool) × (Fin S_tl → Bool) :=
        ((Equiv.arrowCongr (finCongr heq_len) (Equiv.refl Bool)).symm).trans
          (coinSplitEquiv S_hd S_tl)
      let BadAll : Finset (Fin (R * ((lf :: tl).map m).sum) → Bool) :=
        Finset.univ.filter fun c ↦
          ((lf :: tl).foldl (recurLeafFold leafProg R) ([], List.ofFn c)).1.reverse ≠
            (lf :: tl).map (fun x ↦ distinctDegreeFactors x.1)
      let BadProd : Finset ((Fin S_hd → Bool) × (Fin S_tl → Bool)) :=
        (Finset.univ.filter fun c : Fin S_hd → Bool ↦ ¬ GoodHd c) ×ˢ Finset.univ ∪
          Finset.univ ×ˢ (Finset.univ.filter fun c : Fin S_tl → Bool ↦
            (tl.foldl (recurLeafFold leafProg R) ([], List.ofFn c)).1.reverse ≠
              tl.map (fun x ↦ distinctDegreeFactors x.1))
      have hsub : BadAll.map e.toEmbedding ⊆ BadProd := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨c, hc, rfl⟩
        simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        set c' : Fin (S_hd + S_tl) → Bool := c ∘ Fin.cast heq_len
        have hof : List.ofFn c = List.ofFn c' := (ofFn_comp_cast heq_len c).symm
        have htk : (List.ofFn c).take S_hd = List.ofFn (e c).1 := by
          rw [hof, ofFn_take_castAdd c']
          refine congrArg List.ofFn ?_
          funext i; dsimp only [e, Equiv.trans_apply]; rw [coinSplitEquiv_fst]
          exact congrArg c (Fin.ext rfl)
        have hdr : (List.ofFn c).drop S_hd = List.ofFn (e c).2 := by
          rw [hof, ofFn_drop_natAdd c']
          refine congrArg List.ofFn ?_
          funext j; dsimp only [e, Equiv.trans_apply]; rw [coinSplitEquiv_snd]
          exact congrArg c (Fin.ext rfl)
        have hfold_eq : ((lf :: tl).foldl (recurLeafFold leafProg R) ([], List.ofFn c)).1.reverse =
            leafMajorityAns leafProg R lf (List.ofFn (e c).1) ::
              (tl.foldl (recurLeafFold leafProg R) ([], List.ofFn (e c).2)).1.reverse := by
          rw [List.foldl_cons]
          set step := recurLeafFold leafProg R ([], List.ofFn c) lf
          have hstep1 : step.1 = [leafMajorityAns leafProg R lf (List.ofFn (e c).1)] := by
            dsimp only [step, recurLeafFold, leafMajorityAns]
            congr 1; congr 1; congr 1
            rw [collectSlices_take (leafEvalRaw leafProg lf) (m lf) R [] (List.ofFn c), htk]
          have hstep2 : step.2 = List.ofFn (e c).2 := by
            dsimp only [step, recurLeafFold]; rw [drop_collectSlices]; exact hdr
          rw [recurLeafFold_append, hstep1, hstep2, List.reverse_append]; rfl
        have hc' : leafMajorityAns leafProg R lf (List.ofFn (e c).1) ::
              (tl.foldl (recurLeafFold leafProg R) ([], List.ofFn (e c).2)).1.reverse ≠
            distinctDegreeFactors lf.1 :: tl.map (fun x ↦ distinctDegreeFactors x.1) := by
          rwa [← hfold_eq]
        rw [ne_eq, List.cons.injEq] at hc'
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
        by_cases h1 : leafMajorityAns leafProg R lf (List.ofFn (e c).1) =
            distinctDegreeFactors lf.1
        · right; exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h2 ↦ hc' ⟨h1, h2⟩⟩⟩
        · left; exact ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun hgood ↦ h1 (hgood_bm _ hgood)⟩, Finset.mem_univ _⟩
      have hcard_le : BadAll.card ≤ BadProd.card := by
        have := Finset.card_le_card hsub; rwa [Finset.card_map] at this
      have hunion := (Finset.card_union_le _ _).trans' hcard_le
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at hunion
      have hcast_u : (BadAll.card : ℝ) ≤
          ((Finset.univ.filter fun c : Fin S_hd → Bool ↦ ¬ GoodHd c).card : ℝ) * (2 : ℝ) ^ S_tl +
            (2 : ℝ) ^ S_hd * ((Finset.univ.filter fun c : Fin S_tl → Bool ↦
              (tl.foldl (recurLeafFold leafProg R) ([], List.ofFn c)).1.reverse ≠
                tl.map (fun x ↦ distinctDegreeFactors x.1)).card : ℝ) := by
        exact_mod_cast hunion
      have hpow_mul : (2 : ℝ) ^ S_hd * (2 : ℝ) ^ S_tl = (2 : ℝ) ^ (R * ((lf :: tl).map m).sum) := by
        rw [← pow_add, heq_len]
      have hprod_le : (BadAll.card : ℝ) ≤
          (1 / (8 * (n : ℝ)) * (2 : ℝ) ^ S_hd) * (2 : ℝ) ^ S_tl +
            (2 : ℝ) ^ S_hd * (((tl.length : ℝ) / (8 * (n : ℝ))) * (2 : ℝ) ^ S_tl) :=
        hcast_u.trans (add_le_add (mul_le_mul_of_nonneg_right hbad_hd_card (by positivity))
          (mul_le_mul_of_nonneg_left iht (by positivity)))
      calc (BadAll.card : ℝ)
          ≤ ((1 + (tl.length : ℝ)) / (8 * (n : ℝ))) * ((2 : ℝ) ^ S_hd * (2 : ℝ) ^ S_tl) :=
            hprod_le.trans_eq (by ring)
        _ = (((lf :: tl).length : ℝ) / (8 * (n : ℝ))) * (2 : ℝ) ^ (R * ((lf :: tl).map m).sum) := by
            rw [hpow_mul, List.length_cons]; push_cast; ring
  have hbad_lvs := hbad_tail leaves fun lf hlf ↦
    ⟨hlvs_v lf hlf, (List.le_sum_of_mem (List.mem_map_of_mem hlf)).trans hlvs_sum.le⟩
  let eAll : (Fin (P.numCoins.eval F (f, k)) → Bool) ≃ (Fin (R * (leaves.map m).sum) → Bool) :=
    Equiv.arrowCongr (finCongr hnc_eq) (Equiv.refl Bool)
  let GoodOut : (Fin (P.numCoins.eval F (f, k)) → Bool) → Prop := fun c ↦
    IsDistinctDegreeFactorization f (P.evalWithCoins F (f, k) c) ∧
      P.evalWithCoins F (f, k) c = distinctDegreeFactors f
  let BadOut := Finset.univ.filter fun c : Fin (P.numCoins.eval F (f, k)) → Bool ↦ ¬ GoodOut c
  let BadLeaves := Finset.univ.filter fun c : Fin (R * (leaves.map m).sum) → Bool ↦
    (leaves.foldl (recurLeafFold leafProg R) ([], List.ofFn c)).1.reverse ≠
      leaves.map (fun lf ↦ distinctDegreeFactors lf.1)
  have hsub_out : BadOut.map eAll.toEmbedding ⊆ BadLeaves := by
    intro c' hc'
    rcases Finset.mem_map.mp hc' with ⟨c, hc, rfl⟩
    simp only [BadOut, GoodOut, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgood ↦ hc ?_⟩
    have hev := hev_body (List.ofFn c)
    have hof : List.ofFn (eAll c) = List.ofFn c := ofFn_comp_cast hnc_eq.symm c
    rw [Equiv.coe_toEmbedding, hof] at hgood
    have hscat : (scatterAll n (leaves.map (fun lf ↦ distinctDegreeFactors lf.1))).map List.prod =
        distinctDegreeFactors f := by
      have hm_all : ∀ h ∈ leaves.map Prod.fst, h.Monic := fun h hh ↦ by
        rcases List.mem_map.mp hh with ⟨lf, hlf, rfl⟩; exact (hlvs_v lf hlf).1
      rw [show leaves.map (fun lf ↦ distinctDegreeFactors lf.1) =
        (leaves.map Prod.fst).map distinctDegreeFactors by rw [List.map_map]; rfl]
      exact bucketGroup_scatter_ddf hf_sq hm_all hlvs_prod
    have hout_eq : P.evalWithCoins F (f, k) c = distinctDegreeFactors f := by
      rw [randAlgProg_evalWithCoins_eq]; exact hev.trans (by rw [hgood, hscat])
    exact ⟨hout_eq ▸ isDistinctDegreeFactorization_distinctDegreeFactors hf_mon hf_sq, hout_eq⟩
  have hbad_out_le : (BadOut.card : ℝ) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (P.numCoins.eval F (f, k)) := by
    have hc_le : BadOut.card ≤ BadLeaves.card := by
      have := Finset.card_le_card hsub_out; rwa [Finset.card_map] at this
    have hc_cast : (BadOut.card : ℝ) ≤ (BadLeaves.card : ℝ) := by exact_mod_cast hc_le
    have hlen_r : (leaves.length : ℝ) / (8 * (n : ℝ)) ≤ 1 / 8 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hlen_le : (leaves.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlvs_len
      linarith only [hlen_le, hn_pos]
    have hpow_eq : (2 : ℝ) ^ (R * (leaves.map m).sum) = (2 : ℝ) ^ (P.numCoins.eval F (f, k)) := by
      rw [hnc_eq]
    calc (BadOut.card : ℝ) ≤ (BadLeaves.card : ℝ) := hc_cast
      _ ≤ ((leaves.length : ℝ) / (8 * (n : ℝ))) * (2 : ℝ) ^ (R * (leaves.map m).sum) := hbad_lvs
      _ ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (R * (leaves.map m).sum) :=
          mul_le_mul_of_nonneg_right hlen_r (by positivity)
      _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (P.numCoins.eval F (f, k)) := by rw [hpow_eq]
  exact succeedsWithProb_of_bad_card_le P (f, k) _ hbad_out_le

/-- Theorem 2.1 (`\label{recur-split}`, Property 1–3 form): whenever every monic squarefree
polynomial of degree `f.natDegree` divides `∏ i ∈ Finset.Icc 1 k, g i`, `recurSplitProg` outputs
`distinctDegreeFactors f` with probability `≥ 3 / 4` and bounded dynamic bit cost. -/
theorem recursive_splitting_ddf {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hn : 1 ≤ f.natDegree)
    (hAll : ∀ f' : F[X], f'.Monic → Squarefree f' → f'.natDegree = f.natDegree →
      f' ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B)
    (hLeafProb : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.succeedsWithProb F (h, i)
        (· = distinctDegreeFactors (Computability.monicGcd h (g i))) (3 / 4))
    (hLeafCoins : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → leafProg.numCoins.eval F (h, i) ≤ h.natDegree * B)
    (hLeafCoinsCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree →
      h.natDegree ≤ f.natDegree → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.numCoins.bitCost F mc (h, i) ≤ h.natDegree * B)
    (hLeafCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool,
      leafProg.body.bitCost F mc ((h, i), cs) ≤ h.natDegree * B)
    (hLeafDeg : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool, ∀ p ∈ leafProg.body.eval F ((h, i), cs),
      p.natDegree ≤ h.natDegree + leafProg.body.bitCost F mc ((h, i), cs)) :
    (recurSplitProg intervalProg leafProg).succeedsWithProb F (f, k)
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((recurSplitProg intervalProg leafProg).numCoins.eval F (f, k)) → Bool,
        (recurSplitProg intervalProg leafProg).bitCostWithCoins F mc (f, k) coins ≤
          131072 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
            (Computability.bitLen k + 1) ^ 3 * B * (Computability.bitLen (Fintype.card F)) ^ 2 :=
  recursive_splitting_ddf_of_dvd mc g intervalProg leafProg hk hB hf_mon hf_sq hn
    (hAll f hf_mon hf_sq rfl) hIntEval hIntCost hLeafProb hLeafCoins hLeafCoinsCost hLeafCost
    hLeafDeg


end Papers.arxiv_2511_10851
