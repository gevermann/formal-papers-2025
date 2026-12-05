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

public import Papers.arxiv_2511_10851.ArithmeticProgressions
public import Papers.arxiv_2511_10851.RandomizedDDFFromInt
public import Papers.arxiv_2511_10851.RecursiveSplitting

/-!
# Leaf Distinct-Degree Factorization for Strong Divisor Pairs (Property 3 of Theorem 2.1)

This module constructs the mixed-radix `Nat.GeneralizedAP.toList` indexing program `gapElemAtProg`,
the difference-exponent extraction program `leafDiffIntProg`, the Frobenius GCD leaf setup
`leafSetupProg`, the leaf distinct-degree factorization program `randomizedDDFLeafProg`, and the
top-level program `mainPolynomialDDFProg` for Section 4 (`distinct_degree_factor.tex`
lines 378–387) of Chris Umans and Siki Wang, `arXiv:2511.10851`, under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open PaperLib Polynomial
open scoped BigOperators

universe u

section PolynomialDDFLeaf

/-! ### Part 1: Bit-Length and Mixed-Radix `Nat.GeneralizedAP.toList` Helpers -/

private lemma bitLen_add_le_main (x y : ℕ) :
    Computability.bitLen (x + y) ≤ Computability.bitLen x + Computability.bitLen y := by
  refine bitLen_le_of_lt_two_pow (Nat.add_pos_left (Computability.bitLen_pos x) _) ?_
  have hx := bitLen_lt_two_pow x
  have hy := bitLen_lt_two_pow y
  have : 1 ≤ 2 ^ Computability.bitLen x := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ Computability.bitLen y := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma bitLen_pow_le_main (x k : ℕ) :
    Computability.bitLen (x ^ k) ≤ (k + 1) * Computability.bitLen x := by
  refine bitLen_le_of_lt_two_pow (Nat.mul_pos (by omega) (Computability.bitLen_pos x)) ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, zero_add, one_mul]
    exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (Computability.bitLen_pos x))
  · calc x ^ k < (2 ^ Computability.bitLen x) ^ k :=
          Nat.pow_lt_pow_left (bitLen_lt_two_pow x) hk0
      _ = 2 ^ (k * Computability.bitLen x) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((k + 1) * Computability.bitLen x) :=
          Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right _ (Nat.le_succ k))

private lemma fastIntOpCost_mono_main {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    Computability.fastIntOpCost a b ≤ Computability.fastIntOpCost M M := by
  rw [Computability.fastIntOpCost_def, Computability.fastIntOpCost_def, max_self]
  have hm : max (Computability.bitLen a) (Computability.bitLen b) ≤ Computability.bitLen M :=
    max_le (Computability.bitLen_mono ha) (Computability.bitLen_mono hb)
  exact Nat.mul_le_mul hm (Nat.pow_le_pow_left (Computability.bitLen_mono hm) 2)

private lemma list_mem_le_prod_main {xs : List ℕ} (hx : ∀ y ∈ xs, 1 ≤ y) {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.prod := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.prod_cons]
    have hb : 1 ≤ b := hx b List.mem_cons_self
    have hbs : 1 ≤ bs.prod :=
      List.one_le_prod_of_one_le fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Nat.le_mul_of_pos_right a hbs
    · exact (ih (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)) ha').trans
        (Nat.le_mul_of_pos_left _ hb)

private def gapCodeExprMain {V : Computability.ValTy → Type u} :
    List (ℕ × (ℕ × ℕ)) → Computability.AlgExpr V (.list (.prod .nat (.prod .nat .nat)))
  | [] => .nil (a := .prod .nat (.prod .nat .nat))
  | (a, (b, d)) :: tl =>
    .letBind (.natLit a) fun aV ↦
    .letBind (.natLit b) fun bV ↦
    .letBind (.natLit d) fun dV ↦
    .letBind (.pair bV dV) fun bdV ↦
    .letBind (.pair aV bdV) fun itemV ↦
    .letBind (gapCodeExprMain tl) fun tlV ↦
    .cons (a := .prod .nat (.prod .nat .nat)) itemV tlV

private lemma gapCodeExprMain_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (xs : List (ℕ × (ℕ × ℕ))) {K : ℕ}
    (hK : ∀ x ∈ xs, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K) :
    Computability.evalExpr F (gapCodeExprMain xs) =
        (xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2))) ∧
      Computability.bitCostExpr F mc (gapCodeExprMain xs) ≤
        1 + 6 * xs.length * Computability.bitLen K := by
  induction xs with
  | nil => exact ⟨rfl, by simp [gapCodeExprMain]⟩
  | cons x tl ih =>
    rcases x with ⟨a, b, d⟩
    obtain ⟨ha, hb, hd⟩ := hK (a, (b, d)) List.mem_cons_self
    dsimp only at ha hb hd
    obtain ⟨ihev, ihc⟩ := ih fun y hy ↦ hK y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, ?_⟩
    · dsimp only [gapCodeExprMain]
      rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natLit,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind, ihev, evalExpr_cons]
      rfl
    · dsimp only [gapCodeExprMain]
      simp only [bitCostExpr_letBind, bitCostExpr_natLit, bitCostExpr_pair, bitCostExpr_cons,
        evalExpr_natLit, evalExpr_pair, ihev, List.length_cons, ← add_assoc]
      have h1 := Computability.bitLen_mono ha
      have h2 := Computability.bitLen_mono hb
      have h3 := Computability.bitLen_mono hd
      have hk := Computability.bitLen_pos K
      have hrw : 6 * (tl.length + 1) * Computability.bitLen K =
          6 * tl.length * Computability.bitLen K + 6 * Computability.bitLen K := by ring
      generalize Computability.bitCostExpr F mc (gapCodeExprMain tl) = c_tl at ihc ⊢
      linarith only [ihc, h1, h2, h3, hk, hrw]

private def gapElemFoldSem (st : ℕ × ℕ) (p : ℕ × (ℕ × ℕ)) : ℕ × ℕ :=
  let L := p.2.2 + 1
  let rem := st.1 % L
  let q := st.1 / L
  (q, st.2 + (p.1 + rem * p.2.1))

private def gapElemFoldStepExpr {V : Computability.ValTy → Type u}
    (one : V .nat) (st : V (.prod .nat .nat))
    (p : V (.prod .nat (.prod .nat .nat))) : Computability.AlgExpr V (.prod .nat .nat) :=
  .letBind (.fst st) fun curIdx ↦
  .letBind (.snd st) fun accSum ↦
  .letBind (.fst p) fun a ↦
  .letBind (.snd p) fun bd ↦
  .letBind (.fst bd) fun b ↦
  .letBind (.snd bd) fun d ↦
  .letBind (.natAdd d one) fun L ↦
  .letBind (.natMod curIdx L) fun rem ↦
  .letBind (.natDiv curIdx L) fun q ↦
  .letBind (.natMul rem b) fun rb ↦
  .letBind (.natAdd a rb) fun term ↦
  .letBind (.natAdd accSum term) fun accSum' ↦
  .pair q accSum'

/-- Structured `AlgProg` computing `G.toList[idx]` via mixed-radix decoding over
`(encodeGAP G).reverse`. -/
def gapElemAtProg (G : Nat.GeneralizedAP) : Computability.AlgProg.{u} .nat .nat where
  expr idx :=
    .letBind (.natLit 0) fun z ↦
    .letBind (.natLit 1) fun one ↦
    .letBind (gapCodeExprMain (encodeGAP G).reverse) fun revComps ↦
    .letBind (.pair idx z) fun st0 ↦
    .letBind (.listFoldl (a := .prod .nat (.prod .nat .nat)) (s := .prod .nat .nat)
      revComps st0 (gapElemFoldStepExpr one)) fun stFin ↦
    .snd stFin

private lemma flatMap_const_len_getElem? {α β : Type*} (xs : List α) (f : α → List β)
    {L : ℕ} (hL : 0 < L) (hlen : ∀ x ∈ xs, (f x).length = L)
    {idx : ℕ} (hidx : idx < xs.length * L) :
    (xs.flatMap f)[idx]? = xs[idx / L]?.bind fun x ↦ (f x)[idx % L]? := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    have ha_len : (f a).length = L := hlen a List.mem_cons_self
    by_cases hlt : idx < L
    · have hq0 : idx / L = 0 := Nat.div_eq_of_lt hlt
      have hr_eq : idx % L = idx := Nat.mod_eq_of_lt hlt
      rw [List.getElem?_append_left (ha_len ▸ hlt)]
      simp [hq0, hr_eq]
    · have hge : L ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right (ha_len ▸ hge), ha_len]
      have hsub_lt : idx - L < tl.length * L := by
        simp only [List.length_cons, Nat.add_mul, one_mul] at hidx; omega
      have hdiv_eq : idx / L = (idx - L) / L + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.add_div_right _ hL]
      have hmod_sub : (idx - L) % L = idx % L := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]
      rw [ih (fun x hx ↦ hlen x (List.mem_cons_of_mem a hx)) hsub_lt, hdiv_eq,
        List.getElem?_cons_succ, hmod_sub]

private lemma foldl_gapElemFoldSem_eq (cs : List Nat.ArithProg) :
    ∀ {idx : ℕ} (hidx : idx < (Nat.GeneralizedAP.mk cs).prodSize) (acc : ℕ),
      ((encodeGAP ⟨cs⟩).reverse.foldl gapElemFoldSem (idx, acc)).2 =
        acc + (Nat.GeneralizedAP.mk cs).toList[idx]'(by
          rw [Nat.GeneralizedAP.length_toList]; exact hidx) := by
  induction cs using List.reverseRecOn with
  | nil =>
    intro idx hidx acc
    have hi0 : idx = 0 := by simp at hidx; omega
    subst hi0
    simp [encodeGAP_def, Nat.GeneralizedAP.toList_eq_listSum, Nat.GeneralizedAP.listSum_nil]
  | append_singleton init p ih =>
    intro idx hidx acc
    set L := p.bound + 1
    have hL : 0 < L := by dsimp [L]; omega
    have hprod : (Nat.GeneralizedAP.mk (init ++ [p])).prodSize =
        (Nat.GeneralizedAP.mk init).prodSize * L := by
      simp [L]
    have hidx_mul : idx < (Nat.GeneralizedAP.mk init).prodSize * L := hprod ▸ hidx
    have hq_lt : idx / L < (Nat.GeneralizedAP.mk init).prodSize :=
      (Nat.div_lt_iff_lt_mul hL).mpr hidx_mul
    have henc : (encodeGAP ⟨init ++ [p]⟩).reverse =
        (p.start, (p.step, p.bound)) :: (encodeGAP ⟨init⟩).reverse := by
      simp [encodeGAP_def]
    rw [henc, List.foldl_cons]
    change ((encodeGAP ⟨init⟩).reverse.foldl gapElemFoldSem
      (idx / L, acc + (p.start + (idx % L) * p.step))).2 = _
    rw [ih hq_lt]
    have hlen_init : (Nat.GeneralizedAP.mk init).toList.length =
        (Nat.GeneralizedAP.mk init).prodSize := Nat.GeneralizedAP.length_toList _
    have hidx_len : idx < (Nat.GeneralizedAP.mk init).toList.length * L :=
      hlen_init.symm ▸ hidx_mul
    have hf_len : ∀ u ∈ (Nat.GeneralizedAP.mk init).toList,
        (p.toList.map (u + ·)).length = L := fun _ _ ↦ by simp [L]
    have hq_len : idx / L < (Nat.GeneralizedAP.mk init).toList.length := hlen_init.symm ▸ hq_lt
    have hr_len : idx % L < (p.toList.map
        ((Nat.GeneralizedAP.mk init).toList[idx / L]'hq_len + ·)).length := by
      simp only [List.length_map, Nat.ArithProg.length_toList]; exact Nat.mod_lt idx hL
    have hopt := flatMap_const_len_getElem? (Nat.GeneralizedAP.mk init).toList
      (fun u ↦ p.toList.map (u + ·)) hL hf_len hidx_len
    rw [← toList_append_singleton, List.getElem?_eq_getElem (by
        rw [Nat.GeneralizedAP.length_toList]; exact hidx),
      List.getElem?_eq_getElem hq_len] at hopt
    dsimp only [Option.bind] at hopt
    rw [List.getElem?_eq_getElem hr_len] at hopt
    have hget := Option.some.inj hopt
    rw [hget]
    simp only [List.getElem_map, Nat.ArithProg.getElem_toList]
    omega

private lemma foldl_gapElemFoldStepExpr_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (xs : List (ℕ × (ℕ × ℕ))) {K : ℕ} (hK4 : 4 ≤ K)
    (hxs : ∀ x ∈ xs, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K) :
    let bK := Computability.bitLen K
    ∀ {cur acc : ℕ}, cur ≤ K → acc + xs.length * (K + K * K) ≤ K ^ 4 →
      Computability.evalExpr F
          (.listFoldl (xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))
            (ULift.up cur, ULift.up acc) (gapElemFoldStepExpr (ULift.up 1))) =
        (let r := xs.foldl gapElemFoldSem (cur, acc); (ULift.up r.1, ULift.up r.2)) ∧
      Computability.bitCostExpr F mc
          (.listFoldl (xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))
            (ULift.up cur, ULift.up acc) (gapElemFoldStepExpr (ULift.up 1))) ≤
        1 + xs.length * (320 * bK * (Computability.bitLen bK) ^ 2) := by
  intro bK
  have hbK1 : 1 ≤ bK := Computability.bitLen_pos K
  have hbl_K4 : Computability.bitLen (K ^ 4) ≤ 5 * bK := bitLen_pow_le_main K 4
  have hbl_5bK : Computability.bitLen (5 * bK) ≤ 4 * Computability.bitLen bK := by
    have hpos_bb : 1 ≤ Computability.bitLen bK := Computability.bitLen_pos bK
    have hlt : 5 * bK < 2 ^ (Computability.bitLen bK + 3) := by
      have := bitLen_lt_two_pow bK
      rw [pow_add]; change 5 * bK < 2 ^ Computability.bitLen bK * 8; omega
    have hle := bitLen_le_of_lt_two_pow (by omega) hlt
    omega
  have hfi_K4 : Computability.fastIntOpCost (K ^ 4) (K ^ 4) ≤
      80 * bK * (Computability.bitLen bK) ^ 2 := by
    rw [Computability.fastIntOpCost_def, max_self]
    have hbb : Computability.bitLen (Computability.bitLen (K ^ 4)) ≤
        4 * Computability.bitLen bK :=
      (Computability.bitLen_mono hbl_K4).trans hbl_5bK
    calc Computability.bitLen (K ^ 4) * (Computability.bitLen (Computability.bitLen (K ^ 4))) ^ 2
        ≤ (5 * bK) * (4 * Computability.bitLen bK) ^ 2 :=
          Nat.mul_le_mul hbl_K4 (Nat.pow_le_pow_left hbb 2)
      _ = 80 * bK * (Computability.bitLen bK) ^ 2 := by ring
  induction xs with
  | nil =>
    intro cur acc _ _
    exact ⟨rfl, by simp⟩
  | cons x tl ih =>
    intro cur acc hcur hacc_top
    rcases x with ⟨a, b, d⟩
    obtain ⟨ha, hb, hd⟩ := hxs (a, (b, d)) List.mem_cons_self
    dsimp only at ha hb hd
    set L := d + 1
    set rem := cur % L
    set q := cur / L
    set rb := rem * b
    set term := a + rb
    set acc' := acc + term
    have hrem_cur : rem ≤ cur := Nat.mod_le cur L
    have hq_cur : q ≤ cur := Nat.div_le_self cur L
    have hrb_le : rb ≤ K * K := Nat.mul_le_mul (hrem_cur.trans hcur) hb
    have hterm_le : term ≤ K + K * K := Nat.add_le_add ha hrb_le
    have hacc'_top : acc' + tl.length * (K + K * K) ≤ K ^ 4 := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hacc_top
      dsimp only [acc']; omega
    have hK_K4 : K ≤ K ^ 4 := Nat.le_self_pow (by decide) K
    have hK2_K4 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
    have hL_K4 : L ≤ K ^ 4 := by
      have h1 : K + 1 ≤ K ^ 2 := by nlinarith only [hK4]
      dsimp only [L]; omega
    have hrb_K4 : rb ≤ K ^ 4 := by
      have h1 : K * K = K ^ 2 := by ring
      omega
    have hterm_K4 : term ≤ K ^ 4 := by omega
    have hacc_K4 : acc ≤ K ^ 4 := by omega
    have hstep_ev : Computability.evalExpr F
        (gapElemFoldStepExpr (ULift.up 1) (ULift.up cur, ULift.up acc)
          (ULift.up a, (ULift.up b, ULift.up d))) = (ULift.up q, ULift.up acc') := by
      dsimp only [gapElemFoldStepExpr, q, acc', term, rb, rem, L]
      simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natAdd,
        evalExpr_natMod, evalExpr_natDiv, evalExpr_natMul, evalExpr_pair]
    have hstep_c : Computability.bitCostExpr F mc
        (gapElemFoldStepExpr (ULift.up 1) (ULift.up cur, ULift.up acc)
          (ULift.up a, (ULift.up b, ULift.up d))) ≤
        319 * bK * (Computability.bitLen bK) ^ 2 := by
      dsimp only [gapElemFoldStepExpr]
      simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natAdd,
        bitCostExpr_natMod, bitCostExpr_natDiv, bitCostExpr_natMul, bitCostExpr_pair,
        evalExpr_fst, evalExpr_snd, evalExpr_natAdd, evalExpr_natMod, evalExpr_natDiv,
        evalExpr_natMul, Computability.bitLen_one, ← add_assoc]
      have hc1 := (fastIntOpCost_mono_main (hcur.trans hK_K4) hL_K4).trans hfi_K4
      have hc2 := (fastIntOpCost_mono_main ((hrem_cur.trans hcur).trans hK_K4)
        (hb.trans hK_K4)).trans hfi_K4
      have hbl_d : max (Computability.bitLen d) 1 ≤ 5 * bK :=
        max_le ((Computability.bitLen_mono (hd.trans hK_K4)).trans hbl_K4) (by omega)
      have hbl_ar : max (Computability.bitLen a) (Computability.bitLen rb) ≤ 5 * bK :=
        max_le ((Computability.bitLen_mono (ha.trans hK_K4)).trans hbl_K4)
          ((Computability.bitLen_mono hrb_K4).trans hbl_K4)
      have hbl_at : max (Computability.bitLen acc) (Computability.bitLen term) ≤ 5 * bK :=
        max_le ((Computability.bitLen_mono hacc_K4).trans hbl_K4)
          ((Computability.bitLen_mono hterm_K4).trans hbl_K4)
      have h1_u : 1 ≤ bK * (Computability.bitLen bK) ^ 2 :=
        Nat.mul_pos (by omega) (Nat.pow_pos (Computability.bitLen_pos bK))
      have hbK_u : bK ≤ bK * (Computability.bitLen bK) ^ 2 :=
        Nat.le_mul_of_pos_right bK (Nat.pow_pos (Computability.bitLen_pos bK))
      dsimp only [L, rem, rb, term] at hc1 hc2 hbl_ar hbl_at ⊢
      generalize Computability.fastIntOpCost cur (d + 1) = fi1 at hc1 ⊢
      generalize Computability.fastIntOpCost (cur % (d + 1)) b = fi2 at hc2 ⊢
      linarith only [hc1, hc2, hbl_d, hbl_ar, hbl_at, h1_u, hbK_u]
    obtain ⟨ihev, ihc⟩ := ih (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))
      (hq_cur.trans hcur) hacc'_top
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, evalExpr_listFoldl, List.foldl_cons]; dsimp only
      rw [hstep_ev, ← evalExpr_listFoldl]
      exact ihev
    · rw [List.map_cons, bitCostExpr_listFoldl, listFoldlCost_cons]; dsimp only
      rw [hstep_ev, List.length_cons, Nat.add_mul, one_mul]
      rw [bitCostExpr_listFoldl] at ihc
      have h1_u : 1 ≤ bK * (Computability.bitLen bK) ^ 2 :=
        Nat.mul_pos hbK1 (Nat.pow_pos (Computability.bitLen_pos bK))
      have h319_eq : 319 * bK * (Computability.bitLen bK) ^ 2 =
          319 * (bK * (Computability.bitLen bK) ^ 2) := by ring
      have h320_eq : 320 * bK * (Computability.bitLen bK) ^ 2 =
          320 * (bK * (Computability.bitLen bK) ^ 2) := by ring
      rw [h319_eq] at hstep_c
      rw [h320_eq] at ihc ⊢
      generalize bK * (Computability.bitLen bK) ^ 2 = u_bK at h1_u hstep_c ihc ⊢
      generalize Computability.bitCostExpr F mc
        (gapElemFoldStepExpr (ULift.up 1) (ULift.up cur, ULift.up acc)
          (ULift.up a, (ULift.up b, ULift.up d))) = c_hd at hstep_c ⊢
      generalize Computability.listFoldlCost
        (tl.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))
        (ULift.up q, ULift.up acc')
        (fun acc x ↦ Computability.evalExpr F (gapElemFoldStepExpr (ULift.up 1) acc x))
        (fun acc x ↦ Computability.bitCostExpr F mc (gapElemFoldStepExpr (ULift.up 1) acc x)) =
          c_tl at ihc ⊢
      linarith only [h1_u, hstep_c, ihc]

/-- Specification and bit-cost bound for `gapElemAtProg G`: for `idx < G.prodSize` and component
bound `M`, `(gapElemAtProg G).eval F idx = G.toList[idx]` in
`O((G.dim + 1) * bK * (bitLen bK) ^ 2)` bit operations
(`bK := bitLen (M + G.prodSize + G.dim + 4)`). -/
theorem gapElemAtProg_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (G : Nat.GeneralizedAP) {M : ℕ}
    (hM : ∀ p ∈ G.components, p.start ≤ M ∧ p.step ≤ M)
    {idx : ℕ} (hidx : idx < G.prodSize) :
    let bK := Computability.bitLen (M + G.prodSize + G.dim + 4)
    (gapElemAtProg G).eval F idx =
        G.toList[idx]'(G.length_toList ▸ hidx) ∧
      (gapElemAtProg G).bitCost F mc idx ≤
        340 * (G.dim + 1) * bK * (Computability.bitLen bK) ^ 2 := by
  intro bK
  set K := M + G.prodSize + G.dim + 4
  have hK4 : 4 ≤ K := by dsimp [K]; omega
  have hbK1 : 1 ≤ bK := Computability.bitLen_pos K
  have hbbK1 : 1 ≤ (Computability.bitLen bK) ^ 2 :=
    Nat.one_le_pow 2 _ (Computability.bitLen_pos bK)
  have hrev_len : (encodeGAP G).reverse.length = G.dim := by
    rw [List.length_reverse, length_encodeGAP]
  have hK_rev : ∀ x ∈ (encodeGAP G).reverse, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K := by
    intro x hx
    rw [List.mem_reverse, encodeGAP_def, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    obtain ⟨hs, hst⟩ := hM p hp
    have hbd : p.bound ≤ G.prodSize := by
      have h1 : p.bound + 1 ≤ G.prodSize := by
        rw [Nat.GeneralizedAP.prodSize_eq_prod]
        exact list_mem_le_prod_main
          (fun y hy ↦ by rcases List.mem_map.mp hy with ⟨q, _, rfl⟩; omega)
          (List.mem_map.mpr ⟨p, hp, rfl⟩)
      omega
    dsimp only [K]; exact ⟨by omega, by omega, by omega⟩
  have hc_code := gapCodeExprMain_spec (F := F) mc (encodeGAP G).reverse hK_rev
  have hcur_le : idx ≤ K := by dsimp [K]; omega
  have hacc_top : 0 + (encodeGAP G).reverse.length * (K + K * K) ≤ K ^ 4 := by
    rw [hrev_len, zero_add]
    have hdim_K : G.dim ≤ K := by dsimp [K]; omega
    have hKK : K + K * K ≤ 2 * K ^ 2 := by nlinarith only [hK4]
    have h2K3 : 2 * K ^ 3 ≤ K ^ 4 := by
      calc 2 * K ^ 3 ≤ K * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = K ^ 4 := by ring
    calc G.dim * (K + K * K) ≤ K * (2 * K ^ 2) := Nat.mul_le_mul hdim_K hKK
      _ = 2 * K ^ 3 := by ring
      _ ≤ K ^ 4 := h2K3
  obtain ⟨hf_ev, hf_c⟩ := foldl_gapElemFoldStepExpr_spec (F := F) mc
    (encodeGAP G).reverse hK4 hK_rev hcur_le hacc_top
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq]
    change (Computability.evalExpr F ((gapElemAtProg G).expr (ULift.up idx))).down = _
    dsimp only [gapElemAtProg]
    rw [evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, hc_code.1,
      evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, hf_ev, evalExpr_snd]
    rcases G with ⟨cs⟩
    simpa using foldl_gapElemFoldSem_eq cs hidx 0
  · rw [algProg_bitCost_eq]
    change Computability.bitCostExpr F mc ((gapElemAtProg G).expr (ULift.up idx)) ≤ _
    dsimp only [gapElemAtProg]
    rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, hc_code.1,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, hf_ev, bitCostExpr_snd]
    simp only [Computability.bitLen_zero, Computability.bitLen_one, ← add_assoc]
    have hcode_u := hc_code.2
    rw [hrev_len] at hcode_u hf_c
    have h1 : bK ≤ bK * (Computability.bitLen bK) ^ 2 := Nat.le_mul_of_pos_right bK (by omega)
    have h2 : 1 ≤ bK * (Computability.bitLen bK) ^ 2 := Nat.mul_pos (by omega) (by omega)
    have h3 : 6 * G.dim * bK ≤ 6 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) := by
      calc 6 * G.dim * bK ≤ 6 * (G.dim + 1) * bK :=
            Nat.mul_le_mul_right bK (Nat.mul_le_mul_left 6 (Nat.le_succ _))
        _ ≤ 6 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) :=
            Nat.mul_le_mul_left _ h1
    have h4 : G.dim * (320 * bK * (Computability.bitLen bK) ^ 2) ≤
        320 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) := by
      calc G.dim * (320 * bK * (Computability.bitLen bK) ^ 2)
          ≤ (G.dim + 1) * (320 * bK * (Computability.bitLen bK) ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = 320 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) := by ring
    have h5 : 10 ≤ 10 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) := by
      calc 10 = 10 * 1 * 1 := by ring
        _ ≤ 10 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) h2
    dsimp only [K] at hcode_u hf_c
    have hrw : 340 * (G.dim + 1) * bK * (Computability.bitLen bK) ^ 2 =
        340 * (G.dim + 1) * (bK * (Computability.bitLen bK) ^ 2) := by ring
    generalize Computability.bitCostExpr F mc (gapCodeExprMain (encodeGAP G).reverse) = c_cd
      at hcode_u ⊢
    generalize Computability.bitCostExpr F mc
      (.listFoldl ((encodeGAP G).reverse.map fun x ↦
          (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))
        (ULift.up idx, ULift.up 0) (gapElemFoldStepExpr (ULift.up 1))) = c_fl at hf_c ⊢
    linarith only [hcode_u, hf_c, h3, h4, h5, hrw]

/-! ### Part 2: Leaf Integer Difference, Frobenius GCD Setup, and `randomizedDDFLeafProg` -/

/-- Pure-integer leaf program computing `|S.toList[(i - 1) % |S|] - T.toList[(i - 1) / |S|]|`
for `1 ≤ i ≤ S.prodSize * T.prodSize`. -/
def leafDiffIntProg (S T : Nat.GeneralizedAP) : Computability.AlgProg.{u} .nat .nat where
  expr i :=
    .letBind (.natLit 1) fun one ↦
    .letBind (.natLit S.prodSize) fun szS ↦
    .letBind (.natSub i one) fun i0 ↦
    .letBind (.natMod i0 szS) fun j ↦
    .letBind (.natDiv i0 szS) fun ell ↦
    .letBind ((gapElemAtProg S).expr j) fun s ↦
    .letBind ((gapElemAtProg T).expr ell) fun t ↦
    .letBind (.natLt s t) fun sLtT ↦
    .ite sLtT (.natSub t s) (.natSub s t)

/-- Leaf setup program computing `(w, P)` where `P = (leafDiffIntProg S T) i` and
`w = monicGcd (X ^ (|F| ^ P) %ₘ h - X) h = monicGcd h (diffPolySeq1 F S.toList T.toList i)`. -/
def leafSetupProg (S T : Nat.GeneralizedAP) :
    Computability.AlgProg.{u} (.prod .poly .nat) (.prod .poly .nat) where
  expr inp :=
    .letBind (.fst inp) fun h ↦
    .letBind (.snd inp) fun i ↦
    .letBind ((leafDiffIntProg S T).expr i) fun P ↦
    .letBind (.pair h P) fun hP ↦
    .letBind (highQPowerProg.expr hP) fun rem ↦
    .letBind .polyX fun px ↦
    .letBind (.polySub rem px) fun diffP ↦
    .letBind (.polyMonicGcd diffP h) fun w ↦
    .pair w P

/-- Leaf randomized distinct-degree factorization program realizing Property 3 of Theorem 2.1:
guards `deg(w) == 0` (`w = 1`, returning `[]` with `0` coins) and otherwise invokes
`randomizedDDFFromIntProg` on `(w, P)`. -/
def randomizedDDFLeafProg (S T : Nat.GeneralizedAP) :
    Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly) where
  numCoins :=
    { expr := fun inp ↦
        .letBind ((leafSetupProg S T).expr inp) fun wP ↦
        .letBind (.fst wP) fun w ↦
        .letBind (.polyDeg w) fun dw ↦
        .letBind (.natLit 0) fun z ↦
        .letBind (.natEq dw z) fun isDeg0 ↦
        .ite isDeg0 (.var z) (randomizedDDFFromIntProg.numCoins.expr wP) }
  body :=
    { expr := fun inpC ↦
        .letBind (.fst inpC) fun inp ↦
        .letBind (.snd inpC) fun coins ↦
        .letBind ((leafSetupProg S T).expr inp) fun wP ↦
        .letBind (.fst wP) fun w ↦
        .letBind (.polyDeg w) fun dw ↦
        .letBind (.natLit 0) fun z ↦
        .letBind (.natEq dw z) fun isDeg0 ↦
        .ite isDeg0 (.nil (a := .poly))
          (.letBind (.pair wP coins) fun wPC ↦
            randomizedDDFFromIntProg.body.expr wPC) }

private lemma monicGcd_rem_sub_X_eq_monicGcd_diffPoly {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h) {s t : ℕ} :
    let P := Int.natAbs ((s : ℤ) - (t : ℤ))
    let rem := X ^ (Fintype.card F ^ P) %ₘ h
    Computability.monicGcd (rem - X) h = dvdDegFactor h P ∧
      Computability.monicGcd h (X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t)) =
        dvdDegFactor h P := by
  intro P rem
  refine ⟨?_, ?_⟩
  · rw [← monicGcd_X_pow_card_pow_sub_X hh_mon hh_sq P]
    refine Polynomial.eq_of_monic_of_associated
      (Computability.monic_monicGcd (Or.inr hh_mon.ne_zero))
      (Computability.monic_monicGcd (Or.inr hh_mon.ne_zero))
      (associated_of_dvd_dvd ?_ ?_)
    · rw [Computability.dvd_monicGcd_iff]
      have hd1 := Computability.monicGcd_dvd_left (rem - X) h
      have hd2 := Computability.monicGcd_dvd_right (rem - X) h
      refine ⟨?_, hd2⟩
      have hdiv := Polynomial.modByMonic_add_div (X ^ (Fintype.card F ^ P)) h
      have heq : (X ^ (Fintype.card F ^ P) - X : F[X]) =
          (rem - X) + h * (X ^ (Fintype.card F ^ P) /ₘ h) := by
        dsimp only [rem] at *; linear_combination -hdiv
      rw [heq]; exact dvd_add hd1 (hd2.trans (dvd_mul_right _ _))
    · rw [Computability.dvd_monicGcd_iff]
      have hd1 := Computability.monicGcd_dvd_left (X ^ (Fintype.card F ^ P) - X) h
      have hd2 := Computability.monicGcd_dvd_right (X ^ (Fintype.card F ^ P) - X) h
      refine ⟨?_, hd2⟩
      have hdiv := Polynomial.modByMonic_add_div (X ^ (Fintype.card F ^ P)) h
      have heq : rem - X =
          (X ^ (Fintype.card F ^ P) - X) - h * (X ^ (Fintype.card F ^ P) /ₘ h) := by
        dsimp only [rem] at *; linear_combination hdiv
      rw [heq]; exact dvd_sub hd1 (hd2.trans (dvd_mul_right _ _))
  · rw [← difference_polys_gcd hh_mon hh_sq s t]
    refine Polynomial.eq_of_monic_of_associated
      (Computability.monic_monicGcd (Or.inl hh_mon.ne_zero))
      (Computability.monic_monicGcd (Or.inr hh_mon.ne_zero))
      (associated_of_dvd_dvd ?_ ?_)
    · rw [Computability.dvd_monicGcd_iff]
      exact ⟨Computability.monicGcd_dvd_right _ _, Computability.monicGcd_dvd_left _ _⟩
    · rw [Computability.dvd_monicGcd_iff]
      exact ⟨Computability.monicGcd_dvd_right _ _, Computability.monicGcd_dvd_left _ _⟩

private lemma leafDiffIntProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hST : IsStrongDivisorPair n α β δ S T)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.prodSize * T.prodSize) :
    let P := (leafDiffIntProg S T).eval F i
    let Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
    let Lr : ℝ := Real.log ((n : ℝ) + 2)
    1 ≤ P ∧ P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ ∧
      (∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset,
        P = Int.natAbs ((s : ℤ) - (t : ℤ)) ∧
        diffPolySeq1 F S.toList T.toList i =
          X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t)) ∧
      ((leafDiffIntProg S T).bitCost F mc i : ℝ) ≤
        400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4 := by
  dsimp only
  generalize hP_def : (leafDiffIntProg S T).eval F i = P
  set Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
  set Lr : ℝ := Real.log ((n : ℝ) + 2)
  rcases isStrongDivisorPair_iff.mp hST with
    ⟨_, _, hDimS, hDimT, hCS, hCT, hvS, hvT, hProdS, hProdT, hdiv⟩
  set M := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  set rest := S.prodSize + T.prodSize + S.dim + T.dim + S.prodSize * T.prodSize + 3
  set K_all := M + rest
  set bK := Computability.bitLen K_all
  have ⟨hP1, hP_M, hex_st, hnat_c⟩ :
      1 ≤ P ∧ P ≤ M ∧
        (∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset,
          P = Int.natAbs ((s : ℤ) - (t : ℤ)) ∧
          diffPolySeq1 F S.toList T.toList i =
            X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t)) ∧
        (leafDiffIntProg S T).bitCost F mc i ≤
          400 * (S.dim + T.dim + 2) * bK * (Computability.bitLen bK) ^ 2 := by
    have hMS : ∀ p ∈ S.components, p.start ≤ M ∧ p.step ≤ M := fun p hp ↦
      ⟨Nat.le_floor (hCS p hp).2.1, Nat.le_floor (hCS p hp).2.2⟩
    have hMT : ∀ p ∈ T.components, p.start ≤ M ∧ p.step ≤ M := fun p hp ↦
      ⟨Nat.le_floor (hCT p hp).2.1, Nat.le_floor (hCT p hp).2.2⟩
    have hposS : 0 < S.prodSize := S.prodSize_pos
    have hposT : 0 < T.prodSize := T.prodSize_pos
    have hi0_lt : i - 1 < S.prodSize * T.prodSize := by omega
    set j := (i - 1) % S.prodSize
    set ell := (i - 1) / S.prodSize
    have hj_lt : j < S.prodSize := Nat.mod_lt _ hposS
    have hell_lt : ell < T.prodSize :=
      (Nat.div_lt_iff_lt_mul hposS).mpr (mul_comm S.prodSize T.prodSize ▸ hi0_lt)
    obtain ⟨hs_ev, hs_c⟩ := gapElemAtProg_spec (F := F) mc S hMS hj_lt
    obtain ⟨ht_ev, ht_c⟩ := gapElemAtProg_spec (F := F) mc T hMT hell_lt
    set s := S.toList[j]'(S.length_toList ▸ hj_lt)
    set t := T.toList[ell]'(T.length_toList ▸ hell_lt)
    have hs_fin : s ∈ S.toFinset := by
      rw [Nat.GeneralizedAP.toFinset_eq_toList_toFinset, List.mem_toFinset]
      exact List.getElem_mem _
    have ht_fin : t ∈ T.toFinset := by
      rw [Nat.GeneralizedAP.toFinset_eq_toList_toFinset, List.mem_toFinset]
      exact List.getElem_mem _
    have hpos_diff : (0 : ℤ) < (s : ℤ) - (t : ℤ) := hdiv.pos ⟨s, hs_fin, t, ht_fin, rfl⟩
    have hts_lt : t < s := by omega
    have hs_le_M : s ≤ M := Nat.le_floor (hvS s hs_fin).2
    have ht_le_M : t ≤ M := Nat.le_floor (hvT t ht_fin).2
    have hs_expr : Computability.evalExpr F
        ((gapElemAtProg S).expr (ULift.up ((i - 1) % S.prodSize))) = ULift.up s := by
      have h := evalExpr_prog (gapElemAtProg S) (R := F) (β := ℕ) j
      exact h.trans (congrArg ULift.up hs_ev)
    have ht_expr : Computability.evalExpr F
        ((gapElemAtProg T).expr (ULift.up ((i - 1) / S.prodSize))) = ULift.up t := by
      have h := evalExpr_prog (gapElemAtProg T) (R := F) (β := ℕ) ell
      exact h.trans (congrArg ULift.up ht_ev)
    have hP_eq : P = s - t := by
      rw [← hP_def, algProg_eval_eq]
      change (Computability.evalExpr F ((leafDiffIntProg S T).expr (ULift.up i))).down = s - t
      dsimp only [leafDiffIntProg]
      rw [evalExpr_letBind, evalExpr_natLit,
        evalExpr_letBind, evalExpr_natLit,
        evalExpr_letBind, evalExpr_natSub,
        evalExpr_letBind, evalExpr_natMod,
        evalExpr_letBind, evalExpr_natDiv,
        evalExpr_letBind, hs_expr,
        evalExpr_letBind, ht_expr,
        evalExpr_letBind, evalExpr_natLt, evalExpr_ite]
      simp only [show ¬ (s < t) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        evalExpr_natSub]
    have hdiff_poly : diffPolySeq1 F S.toList T.toList i =
        X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t) := by
      rw [diffPolySeq1_def]
      have hij : i - 1 = j + ell * S.toList.length := by
        rw [S.length_toList, mul_comm, add_comm]
        exact (Nat.div_add_mod (i - 1) S.prodSize).symm
      rw [hij, diffPolySeq_add_mul F S.toList T.toList (S.length_toList ▸ hj_lt)
        (T.length_toList ▸ hell_lt)]
    refine ⟨by omega, by omega, ⟨s, hs_fin, t, ht_fin, by omega, hdiff_poly⟩, ?_⟩
    have hs_bc := bitCostExpr_prog mc (gapElemAtProg S) (R := F) j
    have ht_bc := bitCostExpr_prog mc (gapElemAtProg T) (R := F) ell
    change Computability.bitCostExpr F mc
      ((gapElemAtProg S).expr (ULift.up ((i - 1) % S.prodSize))) = _ at hs_bc
    change Computability.bitCostExpr F mc
      ((gapElemAtProg T).expr (ULift.up ((i - 1) / S.prodSize))) = _ at ht_bc
    rw [algProg_bitCost_eq]
    change Computability.bitCostExpr F mc ((leafDiffIntProg S T).expr (ULift.up i)) ≤ _
    dsimp only [leafDiffIntProg]
    rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
      bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
      bitCostExpr_letBind, bitCostExpr_natDiv, evalExpr_natDiv,
      bitCostExpr_letBind, hs_bc, hs_expr,
      bitCostExpr_letBind, ht_bc, ht_expr,
      bitCostExpr_letBind, bitCostExpr_natLt, evalExpr_natLt, bitCostExpr_ite]
    simp only [Computability.bitLen_one, show ¬ (s < t) by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, bitCostExpr_natSub, ← add_assoc]
    have hbS : Computability.bitLen (M + S.prodSize + S.dim + 4) ≤ bK :=
      Computability.bitLen_mono (by dsimp [K_all, rest]; omega)
    have hbT : Computability.bitLen (M + T.prodSize + T.dim + 4) ≤ bK :=
      Computability.bitLen_mono (by dsimp [K_all, rest]; omega)
    have hgs : (gapElemAtProg S).bitCost F mc j ≤
        340 * (S.dim + 1) * bK * (Computability.bitLen bK) ^ 2 :=
      hs_c.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbS)
        (Nat.pow_le_pow_left (Computability.bitLen_mono hbS) 2))
    have hgt : (gapElemAtProg T).bitCost F mc ell ≤
        340 * (T.dim + 1) * bK * (Computability.bitLen bK) ^ 2 :=
      ht_c.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbT)
        (Nat.pow_le_pow_left (Computability.bitLen_mono hbT) 2))
    have hi_le_K : i ≤ K_all := by
      have : i ≤ S.prodSize * T.prodSize := hik
      dsimp only [K_all, rest]; omega
    have hfi : Computability.fastIntOpCost (i - 1) S.prodSize ≤
        bK * (Computability.bitLen bK) ^ 2 := by
      have hm := fastIntOpCost_mono_main (a := i - 1) (b := S.prodSize) (M := K_all)
        ((Nat.sub_le i 1).trans hi_le_K) (by dsimp [K_all, rest]; omega)
      have hrhs : Computability.fastIntOpCost K_all K_all = bK * (Computability.bitLen bK) ^ 2 := by
        rw [Computability.fastIntOpCost_def, max_self]
      exact hm.trans_eq hrhs
    have hb1 : Computability.bitLen S.prodSize ≤ bK :=
      Computability.bitLen_mono (by dsimp [K_all, rest]; omega)
    have hb2 : max (Computability.bitLen i) 1 ≤ bK :=
      max_le (Computability.bitLen_mono hi_le_K) (Computability.bitLen_pos _)
    have hb3 : max (Computability.bitLen s) (Computability.bitLen t) ≤ bK :=
      max_le (Computability.bitLen_mono (hs_le_M.trans (Nat.le_add_right M rest)))
        (Computability.bitLen_mono (ht_le_M.trans (Nat.le_add_right M rest)))
    have hu1 : 1 ≤ bK * (Computability.bitLen bK) ^ 2 :=
      Nat.mul_pos (Computability.bitLen_pos _) (Nat.pow_pos (Computability.bitLen_pos _))
    have hbk_u : bK ≤ bK * (Computability.bitLen bK) ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (Computability.bitLen_pos _))
    generalize Computability.fastIntOpCost (i - 1) S.prodSize = fi_i at hfi ⊢
    generalize (gapElemAtProg S).bitCost F mc j = cs_bc at hgs ⊢
    generalize (gapElemAtProg T).bitCost F mc ell = ct_bc at hgt ⊢
    have hover : 1 + Computability.bitLen S.prodSize +
        max (Computability.bitLen i) 1 + 2 * fi_i +
        (1 + 2 * max (Computability.bitLen s) (Computability.bitLen t)) ≤
        40 * (S.dim + T.dim + 2) * (bK * (Computability.bitLen bK) ^ 2) := by
      have h8 : 8 * (bK * (Computability.bitLen bK) ^ 2) ≤
          40 * (S.dim + T.dim + 2) * (bK * (Computability.bitLen bK) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith only [hb1, hb2, hb3, hfi, hu1, hbk_u, h8]
    have hsum_g : 340 * (S.dim + 1) * bK * (Computability.bitLen bK) ^ 2 +
        340 * (T.dim + 1) * bK * (Computability.bitLen bK) ^ 2 =
        340 * (S.dim + T.dim + 2) * (bK * (Computability.bitLen bK) ^ 2) := by ring
    have hrw400 : 400 * (S.dim + T.dim + 2) * bK * (Computability.bitLen bK) ^ 2 =
        400 * (S.dim + T.dim + 2) * (bK * (Computability.bitLen bK) ^ 2) := by ring
    linarith only [hgs, hgt, hover, hsum_g, hrw400]
  refine ⟨hP1, hP_M, hex_st, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : 1 ≤ Lr := one_le_log_add_two hn
  have hLr0 : 0 ≤ Lr := le_trans zero_le_one hlog1
  have hna1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
  have hnd1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ
  have hCk6 : 6 ≤ Ck := by dsimp [Ck]; exact_mod_cast Nat.le_add_left 6 _
  have hCk0 : 0 ≤ Ck := by linarith
  have hblM : (Computability.bitLen M : ℝ) ≤ 3 * (n : ℝ) ^ α := by
    have hm := bitLen_le_of_le_exp (by positivity) (Nat.floor_le (Real.exp_nonneg ((n : ℝ) ^ α)))
    linarith only [hm, hna1]
  have hrest_pow : (rest : ℝ) ≤ 8 * (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := by
    have hp2b : (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := by
      calc (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
        _ = (n : ℝ) ^ ⌈2 * β⌉₊ := Real.rpow_natCast _ _
        _ ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := pow_le_pow_right₀ hn1 (Nat.le_add_right _ _)
    have hpb : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hpd : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := by
      calc (n : ℝ) ^ δ ≤ (n : ℝ) ^ (⌈δ⌉₊ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
        _ = (n : ℝ) ^ ⌈δ⌉₊ := Real.rpow_natCast _ _
        _ ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := pow_le_pow_right₀ hn1 (Nat.le_add_left _ _)
    have hprod_st : (S.prodSize : ℝ) * (T.prodSize : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
      calc (S.prodSize : ℝ) * T.prodSize ≤ (n : ℝ) ^ β * (n : ℝ) ^ β :=
            mul_le_mul hProdS hProdT (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (2 * β) := by rw [← Real.rpow_add (by positivity)]; ring_nf
    have h1_pow : (1 : ℝ) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := one_le_pow₀ hn1
    have hps_u : (S.prodSize : ℝ) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := hProdS.trans (hpb.trans hp2b)
    have hpt_u : (T.prodSize : ℝ) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := hProdT.trans (hpb.trans hp2b)
    have hds_u : (S.dim : ℝ) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := hDimS.trans hpd
    have hdt_u : (T.dim : ℝ) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) := hDimT.trans hpd
    have hpst_u : (S.prodSize : ℝ) * (T.prodSize : ℝ) ≤ (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) :=
      hprod_st.trans hp2b
    dsimp only [rest]; push_cast
    linarith only [hps_u, hpt_u, hds_u, hdt_u, hpst_u, h1_pow]
  have hbl_rest : (Computability.bitLen rest : ℝ) ≤ 4 * Ck * Lr := by
    have hl := log_add_two_le_mul_log hn (Nat.cast_nonneg _) hrest_pow
    have hck : ((⌈2 * β⌉₊ + ⌈δ⌉₊ : ℕ) + 4 : ℝ) ≤ Ck := by dsimp [Ck]; push_cast; linarith
    have hbl4 := bitLen_le_four_mul_log_add_two rest
    nlinarith only [hl, hck, hLr0, hbl4]
  have hadd_bK : bK ≤ Computability.bitLen M + Computability.bitLen rest :=
    bitLen_add_le_main M rest
  have hbK_ub : (bK : ℝ) ≤ 7 * Ck * (n : ℝ) ^ α * Lr := by
    have hadd_r : (bK : ℝ) ≤ (Computability.bitLen M : ℝ) + (Computability.bitLen rest : ℝ) := by
      exact_mod_cast hadd_bK
    have h1 : (n : ℝ) ^ α ≤ Ck * (n : ℝ) ^ α * Lr := by
      calc (n : ℝ) ^ α = 1 * (n : ℝ) ^ α * 1 := by ring
        _ ≤ Ck * (n : ℝ) ^ α * Lr :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              hlog1 zero_le_one (by positivity)
    have h2 : Ck * Lr ≤ Ck * (n : ℝ) ^ α * Lr := by
      calc Ck * Lr = Ck * 1 * Lr := by ring
        _ ≤ Ck * (n : ℝ) ^ α * Lr := by gcongr
    linarith only [hadd_r, hblM, hbl_rest, h1, h2]
  have hbbK_ub : (Computability.bitLen bK : ℝ) ≤ 4 * Ck * Lr := by
    set E0 : ℕ := ⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊
    have hbK_n2 : (bK : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (E0 + 3) := by
      have hadd_r : (bK : ℝ) ≤ (Computability.bitLen M : ℝ) + (Computability.bitLen rest : ℝ) := by
        exact_mod_cast hadd_bK
      have hbl_self : (Computability.bitLen rest : ℝ) ≤ (rest : ℝ) + 1 := by
        rw [Computability.bitLen_def]
        exact_mod_cast Nat.add_le_add_right (Nat.log_le_self 2 rest) 1
      have hna_E0 : (n : ℝ) ^ α ≤ ((n : ℝ) + 2) ^ E0 := by
        calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (⌈α⌉₊ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil α)
          _ = (n : ℝ) ^ ⌈α⌉₊ := Real.rpow_natCast _ _
          _ ≤ ((n : ℝ) + 2) ^ ⌈α⌉₊ := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
          _ ≤ ((n : ℝ) + 2) ^ E0 := pow_le_pow_right₀ (by linarith) (by dsimp [E0]; omega)
      have hrest_E0 : (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) ≤ ((n : ℝ) + 2) ^ E0 := by
        calc (n : ℝ) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) ≤ ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + ⌈δ⌉₊) :=
              pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
          _ ≤ ((n : ℝ) + 2) ^ E0 := pow_le_pow_right₀ (by linarith) (by dsimp [E0]; omega)
      have h1_E0 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ E0 := one_le_pow₀ (by linarith)
      have h27 : (27 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by
        calc (27 : ℝ) = 3 ^ 3 := by norm_num
          _ ≤ ((n : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_add]
      nlinarith only [hadd_r, hblM, hbl_self, hrest_pow, hna_E0, hrest_E0, h1_E0, h27]
    have hlog_bK : Real.log ((bK : ℝ) + 2) ≤ Ck * Lr := by
      calc Real.log ((bK : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) ^ (E0 + 3)) :=
            Real.log_le_log (by positivity) hbK_n2
        _ = ((E0 + 3 : ℕ) : ℝ) * Lr := by rw [Real.log_pow]
        _ ≤ Ck * Lr := mul_le_mul_of_nonneg_right
            (by dsimp [Ck, E0]; push_cast; linarith) (by linarith)
    have hbl4_bK := bitLen_le_four_mul_log_add_two bK
    linarith only [hlog_bK, hbl4_bK]
  have hnat_r : ((leafDiffIntProg S T).bitCost F mc i : ℝ) ≤
      400 * ((S.dim : ℝ) + (T.dim : ℝ) + 2) * (bK : ℝ) *
        (Computability.bitLen bK : ℝ) ^ 2 := by
    exact_mod_cast hnat_c
  have hdim_ub : (S.dim : ℝ) + (T.dim : ℝ) + 2 ≤ 4 * (n : ℝ) ^ δ := by
    linarith only [hDimS, hDimT, hnd1]
  have hnad : (n : ℝ) ^ α * (n : ℝ) ^ δ = (n : ℝ) ^ (α + δ) :=
    (Real.rpow_add (by positivity) α δ).symm
  calc ((leafDiffIntProg S T).bitCost F mc i : ℝ)
      ≤ 400 * (4 * (n : ℝ) ^ δ) * (7 * Ck * (n : ℝ) ^ α * Lr) * (4 * Ck * Lr) ^ 2 := by
        refine hnat_r.trans ?_; gcongr
    _ = 179200 * Ck ^ 3 * ((n : ℝ) ^ α * (n : ℝ) ^ δ) * Lr ^ 3 := by ring
    _ = 179200 * (Ck ^ 3 * (n : ℝ) ^ (α + δ) * Lr ^ 3) := by rw [hnad]; ring
    _ ≤ 179200 * (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4) := by
        have hck : Ck ^ 3 ≤ Ck ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
        have hlr : Lr ^ 3 ≤ Lr ^ 4 := pow_le_pow_right₀ hlog1 (by decide)
        have hsub_s : (n : ℝ) ^ (α + δ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β :=
          le_add_of_nonneg_right (by positivity)
        gcongr
    _ ≤ 400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4 := by
        have hp_nn : 0 ≤ Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4 := by positivity
        linarith only [hp_nn]

private lemma ceil_add_one_rpow_main {d n : ℕ} {ε : ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (⌈((d + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ : ℝ) ≤ 5 * (d : ℝ) * (n : ℝ) ^ ε := by
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
  have hpow : ((d + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ 4 * (d : ℝ) * (n : ℝ) ^ ε := by
    calc ((d + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ (2 * (d : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hd1_le (by linarith)
      _ = (2 : ℝ) ^ (1 + ε) * ((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_add (by positivity : (0 : ℝ) < d)]
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * ((d : ℝ) * (n : ℝ) ^ ε) := by
          rw [Real.rpow_one]
          exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdn_r hε0)
              (by positivity)) (by positivity) (by positivity)
      _ = 4 * (d : ℝ) * (n : ℝ) ^ ε := by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
  have h1 : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ ε :=
    one_le_mul_of_one_le_of_one_le hd_r (Real.one_le_rpow (hd_r.trans hdn_r) hε0)
  linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (d + 1)) (1 + ε))]

/-- Specification and bit-cost bounds for `leafSetupProg S T` under `IsStrongDivisorPair`. -/
theorem leafSetupProg_spec {F : Type u} [Field F] [Fintype F]
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hST : IsStrongDivisorPair n α β δ S T)
    {h : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h)
    (hd1 : 1 ≤ h.natDegree) (hdn : h.natDegree ≤ n)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.prodSize * T.prodSize) :
    let P := (leafDiffIntProg S T).eval F i
    let w := Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i)
    let Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
    let Lr : ℝ := Real.log ((n : ℝ) + 2)
    let qB := Computability.bitLen (Fintype.card F)
    (leafSetupProg S T).eval F (h, i) = (w, P) ∧
      1 ≤ P ∧ P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ ∧
      w.Monic ∧ Squarefree w ∧ w.natDegree ≤ h.natDegree ∧
      (∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P) ∧
      ((leafSetupProg S T).bitCost F Computability.quasiLinearMcCost (h, i) : ℝ) ≤
        (h.natDegree : ℝ) *
          (8000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ((leafSetupProg S T).bitCost F (Computability.kuMcCost ε) (h, i) : ℝ) ≤
          (h.natDegree : ℝ) * (n : ℝ) ^ ε *
            (8000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)) := by
  dsimp only
  have hdiff_spec := leafDiffIntProg_spec (F := F) Computability.quasiLinearMcCost
    hn hα hβ hδ hST hi1 hik
  dsimp only at hdiff_spec
  have hP_ev := evalExpr_prog (leafDiffIntProg S T) (R := F) (β := ℕ) i
  change Computability.evalExpr F ((leafDiffIntProg S T).expr (ULift.up i)) =
    ULift.up ((leafDiffIntProg S T).eval F i) at hP_ev
  generalize hP_def : (leafDiffIntProg S T).eval F i = P at hdiff_spec hP_ev ⊢
  generalize hw_def : Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i) = w
  set Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
  set Lr : ℝ := Real.log ((n : ℝ) + 2)
  set qB := Computability.bitLen (Fintype.card F)
  obtain ⟨hP1, hP_exp, ⟨s, _, t, _, hP_abs, hdiff_eq⟩, hdiff_ql⟩ := hdiff_spec
  have hgcd_pair := monicGcd_rem_sub_X_eq_monicGcd_diffPoly hh_mon hh_sq (s := s) (t := t)
  have hw_eq : w = dvdDegFactor h P := by
    rw [← hw_def, hdiff_eq, hP_abs]
    exact hgcd_pair.2
  have hw_mon : w.Monic := hw_eq ▸ monic_dvdDegFactor h P
  have hw_sq : Squarefree w := hw_eq ▸ squarefree_dvdDegFactor h P
  have hw_deg : w.natDegree ≤ h.natDegree := by
    rw [← hw_def]
    exact Polynomial.natDegree_le_of_dvd (Computability.monicGcd_dvd_left h _) hh_mon.ne_zero
  have hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P := fun u hu_irr hu_w ↦ by
    rw [hw_eq] at hu_w
    exact ((irreducible_dvd_dvdDegFactor_iff hh_mon.ne_zero hu_irr).mp hu_w).2
  have ⟨hev, hdecomp⟩ :
      (leafSetupProg S T).eval F (h, i) = (w, P) ∧
      (∀ mc : ℕ → ℕ → ℕ,
        (leafSetupProg S T).bitCost F mc (h, i) ≤
          (leafDiffIntProg S T).bitCost F mc i +
          highQPowerProg.bitCost F mc (h, P) +
          Computability.fastPolyOpCost (2 * h.natDegree) qB +
          3 * h.natDegree * qB + 4) := by
    set rem := X ^ (Fintype.card F ^ P) %ₘ h
    have hgcd1 : Computability.monicGcd (rem - X) h = dvdDegFactor h P := by
      simpa [rem, hP_abs] using hgcd_pair.1
    have hhq_ev := evalExpr_prog highQPowerProg (R := F) (β := F[X]) (h, P)
    rw [highQPowerProg_eval hh_mon P] at hhq_ev
    change Computability.evalExpr F (highQPowerProg.expr (h, ULift.up P)) = rem at hhq_ev
    refine ⟨?_, fun mc ↦ ?_⟩
    · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (h, i) =
          (h, ULift.up i) := rfl
      rw [algProg_eval_eq, hto]; dsimp only [leafSetupProg]
      rw [evalExpr_letBind, evalExpr_fst,
        evalExpr_letBind, evalExpr_snd,
        evalExpr_letBind, hP_ev,
        evalExpr_letBind, evalExpr_pair,
        evalExpr_letBind, hhq_ev,
        evalExpr_letBind, evalExpr_polyX,
        evalExpr_letBind, evalExpr_polySub,
        evalExpr_letBind, evalExpr_polyMonicGcd, evalExpr_pair, hgcd1, hw_eq.symm]
      rfl
    · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (h, i) =
          (h, ULift.up i) := rfl
      have hP_c := bitCostExpr_prog mc (leafDiffIntProg S T) (R := F) i
      change Computability.bitCostExpr F mc ((leafDiffIntProg S T).expr (ULift.up i)) = _ at hP_c
      have hhq_c := bitCostExpr_prog mc highQPowerProg (R := F) (h, P)
      change Computability.bitCostExpr F mc (highQPowerProg.expr (h, ULift.up P)) = _ at hhq_c
      rw [algProg_bitCost_eq, hto]; dsimp only [leafSetupProg]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, hP_c, hP_ev,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, hhq_c, hhq_ev,
        bitCostExpr_letBind, bitCostExpr_polyX, evalExpr_polyX,
        bitCostExpr_letBind, bitCostExpr_polySub, evalExpr_polySub,
        bitCostExpr_letBind, bitCostExpr_polyMonicGcd, bitCostExpr_pair]
      simp only [Nat.card_eq_fintype_card, ← add_assoc]
      have hrem_deg : rem.natDegree ≤ h.natDegree := by
        by_cases hr0 : rem = 0
        · simp [hr0]
        · exact (Polynomial.natDegree_modByMonic_lt _ hh_mon
            (fun h1 ↦ by rw [h1, Polynomial.natDegree_one] at hd1; omega)).le
      have hX_deg : (X : F[X]).natDegree ≤ h.natDegree := Polynomial.natDegree_X_le.trans hd1
      have hsub_deg : (rem - X).natDegree ≤ h.natDegree :=
        (Polynomial.natDegree_sub_le rem X).trans (max_le hrem_deg hX_deg)
      have hds1 : max (Computability.degSize rem) (Computability.degSize (X : F[X])) ≤
          2 * h.natDegree := by
        rw [Computability.degSize_def, Computability.degSize_def]
        exact max_le (by omega) (by omega)
      have hds2 : max (Computability.degSize (rem - X)) (Computability.degSize h) ≤
          2 * h.natDegree := by
        rw [Computability.degSize_def, Computability.degSize_def]
        exact max_le (by omega) (by omega)
      have hfp := Computability.fastPolyOpCost_mono hds2 (le_refl qB)
      have hmul_sub := Nat.mul_le_mul_right qB hds1
      have hq_le : qB ≤ h.natDegree * qB := Nat.le_mul_of_pos_left qB hd1
      dsimp only [qB] at hfp hmul_sub hq_le ⊢
      generalize Computability.fastPolyOpCost
        (max (Computability.degSize (rem - X)) (Computability.degSize h))
        (Computability.bitLen (Fintype.card F)) = fp1 at hfp ⊢
      generalize Computability.fastPolyOpCost (2 * h.natDegree)
        (Computability.bitLen (Fintype.card F)) = fp2 at hfp ⊢
      linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : 1 ≤ Lr := one_le_log_add_two hn
  have hLr0 : 0 ≤ Lr := le_trans zero_le_one hlog1
  have hna1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
  have hqB1 : (1 : ℝ) ≤ (qB : ℝ) := by exact_mod_cast Computability.bitLen_pos _
  have hd_r1 : (1 : ℝ) ≤ (h.natDegree : ℝ) := by exact_mod_cast hd1
  have hCk6 : 6 ≤ Ck := by dsimp [Ck]; exact_mod_cast Nat.le_add_left 6 _
  have hCk0 : 0 ≤ Ck := by linarith
  have hblP : (Computability.bitLen P : ℝ) ≤ 3 * (n : ℝ) ^ α := by
    have hp_r : (P : ℝ) ≤ Real.exp ((n : ℝ) ^ α) :=
      (show (P : ℝ) ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ by exact_mod_cast hP_exp).trans
        (Nat.floor_le (Real.exp_nonneg _))
    have hble := bitLen_le_of_le_exp (by positivity) hp_r
    linarith only [hble, hna1]
  have hbbP : (Computability.bitLen (Computability.bitLen P) : ℝ) ≤ 4 * Ck * Lr := by
    have hbP_n2 : (Computability.bitLen P : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (⌈α⌉₊ + 2) := by
      have hna_c : (n : ℝ) ^ α ≤ ((n : ℝ) + 2) ^ ⌈α⌉₊ := by
        calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (⌈α⌉₊ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil α)
          _ = (n : ℝ) ^ ⌈α⌉₊ := Real.rpow_natCast _ _
          _ ≤ ((n : ℝ) + 2) ^ ⌈α⌉₊ := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
      have h9 : (9 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [hn1]
        nlinarith only [h3]
      have h1_a : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ ⌈α⌉₊ := one_le_pow₀ (by linarith)
      rw [pow_add]
      nlinarith only [hblP, hna_c, h9, h1_a]
    have hlog_bp : Real.log ((Computability.bitLen P : ℝ) + 2) ≤ Ck * Lr := by
      calc Real.log ((Computability.bitLen P : ℝ) + 2)
          ≤ Real.log (((n : ℝ) + 2) ^ (⌈α⌉₊ + 2)) := Real.log_le_log (by positivity) hbP_n2
        _ = ((⌈α⌉₊ + 2 : ℕ) : ℝ) * Lr := by rw [Real.log_pow]
        _ ≤ Ck * Lr := mul_le_mul_of_nonneg_right (by dsimp [Ck]; push_cast; linarith) hLr0
    have hbl4_bp := bitLen_le_four_mul_log_add_two (Computability.bitLen P)
    linarith only [hlog_bp, hbl4_bp]
  have hbld : (Computability.bitLen h.natDegree : ℝ) ≤ 4 * Lr :=
    (Nat.cast_le.mpr (Computability.bitLen_mono hdn)).trans (bitLen_le_four_mul_log_add_two n)
  have hfp_r : (Computability.fastPolyOpCost (2 * h.natDegree) qB : ℝ) +
      3 * (h.natDegree : ℝ) * (qB : ℝ) + 4 ≤
      200 * (h.natDegree : ℝ) * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
        Lr ^ 5 * (qB : ℝ) ^ 3 := by
    have hbl2d : (Computability.bitLen (2 * h.natDegree) : ℝ) ≤ 8 * Lr := by
      have h2m : (Computability.bitLen (2 * h.natDegree) : ℝ) ≤
          2 * (Computability.bitLen h.natDegree : ℝ) := by
        exact_mod_cast bitLen_two_mul_le h.natDegree
      linarith only [h2m, hbld]
    have hfp1 : (Computability.fastPolyOpCost (2 * h.natDegree) qB : ℝ) ≤
        128 * (h.natDegree : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 2 := by
      rw [Computability.fastPolyOpCost_def]; push_cast
      calc 2 * (h.natDegree : ℝ) * (Computability.bitLen (2 * h.natDegree) : ℝ) ^ 2 * (qB : ℝ) ^ 2
          ≤ 2 * (h.natDegree : ℝ) * (8 * Lr) ^ 2 * (qB : ℝ) ^ 2 := by gcongr
        _ = 128 * (h.natDegree : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 2 := by ring
    set V := Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3
    have hck4 : (1 : ℝ) ≤ Ck ^ 4 := one_le_pow₀ (by linarith)
    have hsum1 : (1 : ℝ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (α + δ) := Real.one_le_rpow hn1 (by linarith)
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) β]
    have hlr_V : Lr ^ 2 * (qB : ℝ) ^ 2 ≤ V := by
      have hlr2 : Lr ^ 2 ≤ Lr ^ 5 := pow_le_pow_right₀ hlog1 (by decide)
      have hq2 : (qB : ℝ) ^ 2 ≤ (qB : ℝ) ^ 3 := pow_le_pow_right₀ hqB1 (by decide)
      dsimp only [V]
      calc Lr ^ 2 * (qB : ℝ) ^ 2 = 1 * 1 * Lr ^ 2 * (qB : ℝ) ^ 2 := by ring
        _ ≤ Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by gcongr
    have hq_V : (qB : ℝ) ≤ V := by
      have h1 : (1 : ℝ) ≤ Lr ^ 2 := one_le_pow₀ hlog1
      have h2 : (qB : ℝ) ≤ (qB : ℝ) ^ 2 := le_self_pow₀ hqB1 (by decide)
      have h3 : (qB : ℝ) ≤ Lr ^ 2 * (qB : ℝ) ^ 2 := by nlinarith only [h1, h2, hqB1]
      exact h3.trans hlr_V
    have h1_V : (1 : ℝ) ≤ (h.natDegree : ℝ) * V :=
      one_le_mul_of_one_le_of_one_le hd_r1 (le_trans hqB1 hq_V)
    have hmul_d := mul_le_mul_of_nonneg_left hlr_V (Nat.cast_nonneg (α := ℝ) h.natDegree)
    have hmul_q := mul_le_mul_of_nonneg_left hq_V (Nat.cast_nonneg (α := ℝ) h.natDegree)
    dsimp only [V] at hmul_d hmul_q h1_V
    linarith only [hfp1, hmul_d, hmul_q, h1_V]
  have hhq_common : ∀ {K_m : ℝ}, 1 ≤ K_m →
      1400 * K_m * (h.natDegree : ℝ) * (Computability.bitLen h.natDegree : ℝ) ^ 2 *
          (qB : ℝ) ^ 2 * ((qB : ℝ) + (Computability.bitLen P : ℝ)) +
        320 * (Computability.bitLen P : ℝ) *
          (Computability.bitLen (Computability.bitLen P) : ℝ) ^ 3 ≤
      1500000 * K_m * (h.natDegree : ℝ) * Ck ^ 4 *
        ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by
    intro K_m hKm1
    have hqp : (qB : ℝ) + (Computability.bitLen P : ℝ) ≤ 4 * (n : ℝ) ^ α * (qB : ℝ) := by
      have h1 : (qB : ℝ) ≤ (n : ℝ) ^ α * (qB : ℝ) := by nlinarith only [hna1, hqB1]
      have h2 : 3 * (n : ℝ) ^ α ≤ 3 * (n : ℝ) ^ α * (qB : ℝ) := by nlinarith only [hna1, hqB1]
      linarith only [hblP, h1, h2]
    have hna_sum : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
      have h1 : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) β]
    have ht1 : 1400 * K_m * (h.natDegree : ℝ) * (Computability.bitLen h.natDegree : ℝ) ^ 2 *
        (qB : ℝ) ^ 2 * ((qB : ℝ) + (Computability.bitLen P : ℝ)) ≤
        89600 * K_m * (h.natDegree : ℝ) * Ck ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by
      have hck4 : (1 : ℝ) ≤ Ck ^ 4 := one_le_pow₀ (by linarith)
      have hlr2 : Lr ^ 2 ≤ Lr ^ 5 := pow_le_pow_right₀ hlog1 (by decide)
      calc 1400 * K_m * (h.natDegree : ℝ) * (Computability.bitLen h.natDegree : ℝ) ^ 2 *
            (qB : ℝ) ^ 2 * ((qB : ℝ) + (Computability.bitLen P : ℝ))
          ≤ 1400 * K_m * (h.natDegree : ℝ) * (4 * Lr) ^ 2 * (qB : ℝ) ^ 2 *
              (4 * (n : ℝ) ^ α * (qB : ℝ)) := by gcongr
        _ = 89600 * K_m * (h.natDegree : ℝ) * 1 * (n : ℝ) ^ α * Lr ^ 2 * (qB : ℝ) ^ 3 := by ring
        _ ≤ 89600 * K_m * (h.natDegree : ℝ) * Ck ^ 4 *
              ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by gcongr
    have ht2 : 320 * (Computability.bitLen P : ℝ) *
        (Computability.bitLen (Computability.bitLen P) : ℝ) ^ 3 ≤
        61440 * K_m * (h.natDegree : ℝ) * Ck ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by
      have hkd : (1 : ℝ) ≤ K_m * (h.natDegree : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKm1 hd_r1)
            (one_le_pow₀ hlog1)) (one_le_pow₀ hqB1)
      have hck3 : Ck ^ 3 ≤ Ck ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
      have hsub2 : 61440 * Ck ^ 3 * (n : ℝ) ^ α * Lr ^ 3 ≤
          61440 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 3 := by gcongr
      have hnn_lhs : 0 ≤ 61440 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 3 := by
        positivity
      calc 320 * (Computability.bitLen P : ℝ) *
            (Computability.bitLen (Computability.bitLen P) : ℝ) ^ 3
          ≤ 320 * (3 * (n : ℝ) ^ α) * (4 * Ck * Lr) ^ 3 := by gcongr
        _ = (61440 * Ck ^ 3 * (n : ℝ) ^ α * Lr ^ 3) * 1 := by ring
        _ ≤ (61440 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 3) *
              (K_m * (h.natDegree : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 3) :=
            mul_le_mul hsub2 hkd zero_le_one hnn_lhs
        _ = 61440 * K_m * (h.natDegree : ℝ) * Ck ^ 4 *
              ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by ring
    have hnn_all : 0 ≤ K_m * (h.natDegree : ℝ) * Ck ^ 4 *
        ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by positivity
    linarith only [ht1, ht2, hnn_all]
  refine ⟨hev, hP1, hP_exp, hw_mon, hw_sq, hw_deg, hw_dvd, ?_, fun ε hε0 hε1 ↦ ?_⟩
  · have hdec_r : ((leafSetupProg S T).bitCost F Computability.quasiLinearMcCost (h, i) : ℝ) ≤
        ((leafDiffIntProg S T).bitCost F Computability.quasiLinearMcCost i : ℝ) +
        (highQPowerProg.bitCost F Computability.quasiLinearMcCost (h, P) : ℝ) +
        ((Computability.fastPolyOpCost (2 * h.natDegree) qB : ℝ) +
          3 * (h.natDegree : ℝ) * (qB : ℝ) + 4) := by
      exact_mod_cast (by simpa [add_assoc] using hdecomp Computability.quasiLinearMcCost)
    have hhq_ql : (highQPowerProg.bitCost F Computability.quasiLinearMcCost (h, P) : ℝ) ≤
        1500000 * (h.natDegree : ℝ) * Ck ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by
      have hp_nat := highQPowerProg_bitCost_quasiLinear_le (F := F) hh_mon hd1 P
      refine (Nat.cast_le.mpr hp_nat).trans ?_
      have hc1 := hhq_common (K_m := 1) le_rfl
      dsimp only [qB] at hc1 ⊢
      push_cast
      simpa only [mul_one] using hc1
    set V := Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3
    have hdiff_V : ((leafDiffIntProg S T).bitCost F Computability.quasiLinearMcCost i : ℝ) ≤
        400000 * ((h.natDegree : ℝ) * V) := by
      have hdq : (1 : ℝ) ≤ (h.natDegree : ℝ) * Lr * (qB : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd_r1 hlog1)
          (one_le_pow₀ hqB1)
      calc ((leafDiffIntProg S T).bitCost F Computability.quasiLinearMcCost i : ℝ)
          ≤ (400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4) * 1 := by
            linarith
        _ ≤ (400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4) *
              ((h.natDegree : ℝ) * Lr * (qB : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hdq (by positivity)
        _ = 400000 * ((h.natDegree : ℝ) * V) := by dsimp [V]; ring
    have hhq_V : (highQPowerProg.bitCost F Computability.quasiLinearMcCost (h, P) : ℝ) ≤
        1500000 * ((h.natDegree : ℝ) * V) :=
      hhq_ql.trans_eq (by dsimp [V]; ring)
    have hfp_V : (Computability.fastPolyOpCost (2 * h.natDegree) qB : ℝ) +
        3 * (h.natDegree : ℝ) * (qB : ℝ) + 4 ≤
        200 * ((h.natDegree : ℝ) * V) :=
      hfp_r.trans_eq (by dsimp [V]; ring)
    have hV_nn : 0 ≤ (h.natDegree : ℝ) * V := by dsimp [V]; positivity
    have hgoal_eq : (h.natDegree : ℝ) *
        (8000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3) =
        8000000 * ((h.natDegree : ℝ) * V) := by dsimp [V]; ring
    rw [hgoal_eq]
    linarith only [hdec_r, hdiff_V, hhq_V, hfp_V, hV_nn]
  · have hdec_r : ((leafSetupProg S T).bitCost F (Computability.kuMcCost ε) (h, i) : ℝ) ≤
        ((leafDiffIntProg S T).bitCost F (Computability.kuMcCost ε) i : ℝ) +
        (highQPowerProg.bitCost F (Computability.kuMcCost ε) (h, P) : ℝ) +
        ((Computability.fastPolyOpCost (2 * h.natDegree) qB : ℝ) +
          3 * (h.natDegree : ℝ) * (qB : ℝ) + 4) := by
      exact_mod_cast (by simpa [add_assoc] using hdecomp (Computability.kuMcCost ε))
    have hdiff_ku := (leafDiffIntProg_spec (F := F) (Computability.kuMcCost ε) hn hα hβ hδ hST
      hi1 hik).2.2.2
    have hnε1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε0
    have hceil_u := ceil_add_one_rpow_main hd1 hdn hε0 hε1
    have hhq_ku : (highQPowerProg.bitCost F (Computability.kuMcCost ε) (h, P) : ℝ) ≤
        7500000 * (h.natDegree : ℝ) * (n : ℝ) ^ ε * Ck ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3 := by
      have hp0 : (highQPowerProg.bitCost F (Computability.kuMcCost ε) (h, P) : ℝ) ≤
          1400 * (5 * (n : ℝ) ^ ε) * (h.natDegree : ℝ) *
              (Computability.bitLen h.natDegree : ℝ) ^ 2 *
              (qB : ℝ) ^ 2 * ((qB : ℝ) + (Computability.bitLen P : ℝ)) +
            320 * (Computability.bitLen P : ℝ) *
              (Computability.bitLen (Computability.bitLen P) : ℝ) ^ 3 := by
        have hp_nat := highQPowerProg_bitCost_ku_le (F := F) hε0 hh_mon hd1 P
        refine (Nat.cast_le.mpr hp_nat).trans ?_
        dsimp only [qB]
        push_cast
        have hceil_u' : (⌈((h.natDegree : ℝ) + 1) ^ (1 + ε)⌉₊ : ℝ) ≤
            5 * (h.natDegree : ℝ) * (n : ℝ) ^ ε := by
          push_cast at hceil_u; exact hceil_u
        calc 1400 * (⌈((h.natDegree : ℝ) + 1) ^ (1 + ε)⌉₊ : ℝ) *
              (Computability.bitLen h.natDegree : ℝ) ^ 2 *
              (Computability.bitLen (Fintype.card F) : ℝ) ^ 2 *
              ((Computability.bitLen (Fintype.card F) : ℝ) + (Computability.bitLen P : ℝ)) +
            320 * (Computability.bitLen P : ℝ) *
              (Computability.bitLen (Computability.bitLen P) : ℝ) ^ 3
          ≤ 1400 * (5 * (h.natDegree : ℝ) * (n : ℝ) ^ ε) *
              (Computability.bitLen h.natDegree : ℝ) ^ 2 *
              (Computability.bitLen (Fintype.card F) : ℝ) ^ 2 *
              ((Computability.bitLen (Fintype.card F) : ℝ) + (Computability.bitLen P : ℝ)) +
            320 * (Computability.bitLen P : ℝ) *
              (Computability.bitLen (Computability.bitLen P) : ℝ) ^ 3 := by gcongr
          _ = _ := by ring
      exact hp0.trans ((hhq_common (K_m := 5 * (n : ℝ) ^ ε) (by linarith)).trans_eq (by ring))
    set V := Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3
    have hdiff_V : ((leafDiffIntProg S T).bitCost F (Computability.kuMcCost ε) i : ℝ) ≤
        400000 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) := by
      have hdq : (1 : ℝ) ≤ (h.natDegree : ℝ) * (n : ℝ) ^ ε * Lr * (qB : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd_r1 hnε1) hlog1)
          (one_le_pow₀ hqB1)
      have hdiff_ku' : ((leafDiffIntProg S T).bitCost F (Computability.kuMcCost ε) i : ℝ) ≤
          400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4 := hdiff_ku
      calc ((leafDiffIntProg S T).bitCost F (Computability.kuMcCost ε) i : ℝ)
          ≤ (400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4) * 1 := by
            linarith only [hdiff_ku']
        _ ≤ (400000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 4) *
              ((h.natDegree : ℝ) * (n : ℝ) ^ ε * Lr * (qB : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hdq (by positivity)
        _ = 400000 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) := by dsimp [V]; ring
    have hhq_V : (highQPowerProg.bitCost F (Computability.kuMcCost ε) (h, P) : ℝ) ≤
        7500000 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) :=
      hhq_ku.trans_eq (by dsimp [V]; ring)
    have hfp_V : (Computability.fastPolyOpCost (2 * h.natDegree) qB : ℝ) +
        3 * (h.natDegree : ℝ) * (qB : ℝ) + 4 ≤
        200 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) := by
      have h1 : 200 * (h.natDegree : ℝ) * V ≤ 200 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) := by
        calc 200 * (h.natDegree : ℝ) * V = 200 * ((h.natDegree : ℝ) * 1 * V) := by ring
          _ ≤ 200 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) := by dsimp [V]; gcongr
      exact (hfp_r.trans_eq (by dsimp [V]; ring)).trans h1
    have hV_nn : 0 ≤ (h.natDegree : ℝ) * (n : ℝ) ^ ε * V := by dsimp [V]; positivity
    have hgoal_eq : (h.natDegree : ℝ) * (n : ℝ) ^ ε *
        (8000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3) =
        8000000 * ((h.natDegree : ℝ) * (n : ℝ) ^ ε * V) := by dsimp [V]; ring
    rw [hgoal_eq]
    linarith only [hdec_r, hdiff_V, hhq_V, hfp_V, hV_nn]

/-- Evaluation and bit-cost decomposition of `randomizedDDFLeafProg S T` in terms of
`leafSetupProg S T` and `randomizedDDFFromIntProg`. -/
theorem randomizedDDFLeafProg_decomp {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) (S T : Nat.GeneralizedAP) (h : F[X]) (i : ℕ) :
    let wP := (leafSetupProg S T).eval F (h, i)
    let qB := Computability.bitLen (Fintype.card F)
    (randomizedDDFLeafProg S T).numCoins.eval F (h, i) =
      (if wP.1.natDegree = 0 then 0 else randomizedDDFFromIntProg.numCoins.eval F wP) ∧
    (∀ cs : List Bool,
      (randomizedDDFLeafProg S T).body.eval F ((h, i), cs) =
        (if wP.1.natDegree = 0 then [] else randomizedDDFFromIntProg.body.eval F (wP, cs))) ∧
    (randomizedDDFLeafProg S T).numCoins.bitCost F mc (h, i) ≤
      (leafSetupProg S T).bitCost F mc (h, i) + 3 * (wP.1.natDegree + 1) * qB + 10 +
        (if wP.1.natDegree = 0 then 0
          else randomizedDDFFromIntProg.numCoins.bitCost F mc wP) ∧
    (∀ cs : List Bool,
      (randomizedDDFLeafProg S T).body.bitCost F mc ((h, i), cs) ≤
        (leafSetupProg S T).bitCost F mc (h, i) + 3 * (wP.1.natDegree + 1) * qB + 15 +
          (if wP.1.natDegree = 0 then 0
            else randomizedDDFFromIntProg.body.bitCost F mc (wP, cs))) := by
  dsimp only
  have hsetup_ev := evalExpr_prog (leafSetupProg S T) (R := F) (β := F[X] × ℕ) (h, i)
  change Computability.evalExpr F ((leafSetupProg S T).expr (h, ULift.up i)) =
    (((leafSetupProg S T).eval F (h, i)).1, ULift.up ((leafSetupProg S T).eval F (h, i)).2)
    at hsetup_ev
  generalize hwP_def : (leafSetupProg S T).eval F (h, i) = wP at hsetup_ev ⊢
  set qB := Computability.bitLen (Fintype.card F)
  have hsetup_c := bitCostExpr_prog mc (leafSetupProg S T) (R := F) (h, i)
  change Computability.bitCostExpr F mc ((leafSetupProg S T).expr (h, ULift.up i)) =
    (leafSetupProg S T).bitCost F mc (h, i) at hsetup_c
  have hrnc_ev := evalExpr_prog randomizedDDFFromIntProg.numCoins (R := F) (β := ℕ) wP
  change Computability.evalExpr F (randomizedDDFFromIntProg.numCoins.expr (wP.1, ULift.up wP.2)) =
    ULift.up (randomizedDDFFromIntProg.numCoins.eval F wP) at hrnc_ev
  have hrnc_c := bitCostExpr_prog mc randomizedDDFFromIntProg.numCoins (R := F) wP
  change Computability.bitCostExpr F mc
    (randomizedDDFFromIntProg.numCoins.expr (wP.1, ULift.up wP.2)) =
    randomizedDDFFromIntProg.numCoins.bitCost F mc wP at hrnc_c
  refine ⟨?_, fun cs ↦ ?_, ?_, fun cs ↦ ?_⟩
  · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (h, i) =
        (h, ULift.up i) := rfl
    rw [algProg_eval_eq, hto]; dsimp only [randomizedDDFLeafProg]
    rw [evalExpr_letBind, hsetup_ev,
      evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_polyDeg,
      evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natEq, evalExpr_ite, evalExpr_var, hrnc_ev]
    by_cases hd0 : wP.1.natDegree = 0 <;> simp [hd0]
  · have hto : Computability.AlgType.toSem (R := F)
        (t := .prod (.prod .poly .nat) (.list .bool)) ((h, i), cs) =
        ((h, ULift.up i), cs.map ULift.up) := rfl
    have hrbd_ev := evalExpr_prog randomizedDDFFromIntProg.body (R := F)
      (β := List F[X]) (wP, cs)
    rw [(toSem_list_poly _).1] at hrbd_ev
    change Computability.evalExpr F
      (randomizedDDFFromIntProg.body.expr ((wP.1, ULift.up wP.2), cs.map ULift.up)) =
      randomizedDDFFromIntProg.body.eval F (wP, cs) at hrbd_ev
    rw [algProg_eval_eq, hto, (toSem_list_poly _).2]; dsimp only [randomizedDDFLeafProg]
    rw [evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, hsetup_ev,
      evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_polyDeg,
      evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natEq, evalExpr_ite, evalExpr_nil,
      evalExpr_letBind, evalExpr_pair, hrbd_ev]
    by_cases hd0 : wP.1.natDegree = 0 <;> simp [hd0]
  · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (h, i) =
        (h, ULift.up i) := rfl
    rw [algProg_bitCost_eq, hto]; dsimp only [randomizedDDFLeafProg]
    rw [bitCostExpr_letBind, hsetup_c, hsetup_ev,
      bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
      bitCostExpr_ite, bitCostExpr_var, hrnc_c]
    simp only [Nat.card_eq_fintype_card, Computability.degSize_def, Computability.bitLen_zero,
      ← add_assoc]
    have hbw : max (Computability.bitLen wP.1.natDegree) 1 ≤ (wP.1.natDegree + 1) * qB := by
      have h1 : max (Computability.bitLen wP.1.natDegree) 1 ≤ wP.1.natDegree + 1 := by
        rw [Computability.bitLen_def]
        exact max_le (Nat.add_le_add_right (Nat.log_le_self 2 _) 1) (by omega)
      exact h1.trans (Nat.le_mul_of_pos_right _ (Computability.bitLen_pos _))
    have hwq1 : 1 ≤ (wP.1.natDegree + 1) * qB :=
      Nat.mul_pos (Nat.succ_pos _) (Computability.bitLen_pos _)
    have h3eq : 3 * (wP.1.natDegree + 1) * qB = 3 * ((wP.1.natDegree + 1) * qB) := by ring
    rw [h3eq]
    dsimp only [qB] at hbw hwq1 ⊢
    generalize max (Computability.bitLen wP.1.natDegree) 1 = m_bw at hbw ⊢
    generalize (wP.1.natDegree + 1) * Computability.bitLen (Fintype.card F) = wq at hbw hwq1 ⊢
    generalize (leafSetupProg S T).bitCost F mc (h, i) = c_st
    generalize randomizedDDFFromIntProg.numCoins.bitCost F mc wP = c_nc
    by_cases hd0 : wP.1.natDegree = 0
    · simp only [hd0, decide_true, ↓reduceIte]; omega
    · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · have hto : Computability.AlgType.toSem (R := F)
        (t := .prod (.prod .poly .nat) (.list .bool)) ((h, i), cs) =
        ((h, ULift.up i), cs.map ULift.up) := rfl
    have hrbd_c := bitCostExpr_prog mc randomizedDDFFromIntProg.body (R := F) (wP, cs)
    change Computability.bitCostExpr F mc
      (randomizedDDFFromIntProg.body.expr ((wP.1, ULift.up wP.2), cs.map ULift.up)) =
      randomizedDDFFromIntProg.body.bitCost F mc (wP, cs) at hrbd_c
    rw [algProg_bitCost_eq, hto]; dsimp only [randomizedDDFLeafProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, hsetup_c, hsetup_ev,
      bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
      bitCostExpr_ite, bitCostExpr_nil,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hrbd_c]
    simp only [Nat.card_eq_fintype_card, Computability.degSize_def, Computability.bitLen_zero,
      ← add_assoc]
    have hbw : max (Computability.bitLen wP.1.natDegree) 1 ≤ (wP.1.natDegree + 1) * qB := by
      have h1 : max (Computability.bitLen wP.1.natDegree) 1 ≤ wP.1.natDegree + 1 := by
        rw [Computability.bitLen_def]
        exact max_le (Nat.add_le_add_right (Nat.log_le_self 2 _) 1) (by omega)
      exact h1.trans (Nat.le_mul_of_pos_right _ (Computability.bitLen_pos _))
    have hwq1 : 1 ≤ (wP.1.natDegree + 1) * qB :=
      Nat.mul_pos (Nat.succ_pos _) (Computability.bitLen_pos _)
    have h3eq : 3 * (wP.1.natDegree + 1) * qB = 3 * ((wP.1.natDegree + 1) * qB) := by ring
    rw [h3eq]
    dsimp only [qB] at hbw hwq1 ⊢
    generalize max (Computability.bitLen wP.1.natDegree) 1 = m_bw at hbw ⊢
    generalize (wP.1.natDegree + 1) * Computability.bitLen (Fintype.card F) = wq at hbw hwq1 ⊢
    generalize (leafSetupProg S T).bitCost F mc (h, i) = c_st
    generalize randomizedDDFFromIntProg.body.bitCost F mc (wP, cs) = c_bd
    by_cases hd0 : wP.1.natDegree = 0
    · simp only [hd0, decide_true, ↓reduceIte]; omega
    · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

end PolynomialDDFLeaf

end Papers.arxiv_2511_10851
