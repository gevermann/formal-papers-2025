module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2503_11099.DiscreteProductDetTheory
public import Papers.arxiv_2503_11099.DiscreteProductIS
public import Papers.arxiv_2503_11099.ExtensionDistance
public import Papers.arxiv_2503_11099.Preliminaries

/-!
# Deterministic Algorithm for Discrete Product Total Variation Distance

Formalization of the deterministic two-pointer dynamic programming implementation
`disProdTVDetProg` in `RealRAMProg` and its multiplicative accuracy and runtime complexity
specification `disProdTVDetProg_spec`,
building on the conditional-expectation invariant and cell-mass recurrence in
`DiscreteProductDetTheory.lean`.

## Main declarations

* `disProdTVDetProg`, `disProdTVDetProg_spec`: deterministic two-pointer dynamic programming
  algorithm in `RealRAMProg` and its multiplicative approximation and
  `O((M n^2 / ε) log M log(n / (ε d_TV(P, Q))))` arithmetic-cost specification.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 2 (lines 417–419): `\label{lem:alg1}`.
* Section 3 (`sec:tv-dist-estim`, lines 672–742): `\label{thm-alg-dis-prod-correct}`,
  `\label{alg-dis-prod-tv}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2503_11099

/-! ### 3. Deterministic `RealRAMProg` Dynamic Programming (`lem:alg1`) -/

section DeterministicDP

private lemma ac_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).arithCost = 1 + (k (evalUnaryOp o x)).arithCost := rfl
private lemma dg_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).diagSizes = (k (evalUnaryOp o x)).diagSizes := rfl
private lemma det_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).IsDeterministic = (k (evalUnaryOp o x)).IsDeterministic := rfl
private lemma rd_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).runDet = (k (evalUnaryOp o x)).runDet := rfl
private lemma evU_abs (x : ℝ) : evalUnaryOp .abs x = |x| := rfl
private lemma evB_add (x y : ℝ) : evalBinaryOp .add x y = x + y := rfl
private lemma evB_mul (x y : ℝ) : evalBinaryOp .mul x y = x * y := rfl
private lemma ac_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).arithCost = 1 + (k (evalBinaryOp o x y)).arithCost := rfl
private lemma dg_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).diagSizes = (k (evalBinaryOp o x y)).diagSizes := rfl
private lemma rd_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).runDet = (k (evalBinaryOp o x y)).runDet := rfl
private lemma evU_log (x : ℝ) : evalUnaryOp .log x = Real.log x := rfl
private lemma evU_ceil (x : ℝ) : evalUnaryOp .ceil x = (Int.ceil x : ℝ) := rfl
private lemma evB_sub (x y : ℝ) : evalBinaryOp .sub x y = x - y := rfl
private lemma evB_div (x y : ℝ) : evalBinaryOp .div x y = x / y := rfl
private lemma evB_lt (x y : ℝ) : evalBinaryOp .lt x y = if x < y then 1 else 0 := rfl
private lemma evB_le (x y : ℝ) : evalBinaryOp .le x y = if x ≤ y then 1 else 0 := rfl
private lemma evB_max (x y : ℝ) : evalBinaryOp .max x y = max x y := rfl
private lemma ite_le_zero_eq_one {α : Type*} (x : ℝ) (a b : α) :
    (if evalBinaryOp .le x 0 = 1 then a else b) = if x ≤ 0 then a else b := by
  by_cases hx : x ≤ 0 <;> simp [evB_le, hx]
private lemma evB_lt_eq_true (r u : ℝ) : (if evalBinaryOp .lt r u = 1 then true else false) = true ↔
    r < u := by by_cases h : r < u <;> simp [evB_lt, h]
private lemma evB_le_eq_true (r u : ℝ) : (if evalBinaryOp .le r u = 1 then true else false) = true ↔
    r ≤ u := by by_cases h : r ≤ u <;> simp [evB_le, h]
private lemma nat_ceil_int_ceil_eq (x : ℝ) : Nat.ceil (Int.ceil x : ℝ) = Nat.ceil x :=
  le_antisymm (Nat.ceil_le.mpr (Int.cast_le.mpr (Int.ceil_le.mpr
    (by exact_mod_cast Nat.le_ceil x)))) (Nat.ceil_le.mpr ((Int.le_ceil x).trans (Nat.le_ceil _)))
private lemma sum_ite_lt_succ_of {M : ℕ} (a : Fin M) (g : Fin M → ℝ) :
    (∑ a' : Fin M, if a'.1 < a.1 then g a' else 0) + g a =
      ∑ a' : Fin M, if a'.1 < a.1 + 1 then g a' else 0 := by
  rw [show g a = ∑ a' : Fin M, if a' = a then g a' else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_; rcases eq_or_ne a' a with rfl | hne; · simp
  · have := Fin.val_ne_of_ne hne; simp [hne, show a'.1 < a.1 + 1 ↔ a'.1 < a.1 by omega]
private lemma sum_ite_ge_succ {K : ℕ} (c : Fin K) (g : Fin K → ℝ) :
    (∑ c' : Fin K, if c.1 ≤ c'.1 then g c' else 0) =
      g c + ∑ c' : Fin K, if c.1 + 1 ≤ c'.1 then g c' else 0 := by
  rw [show g c = ∑ c' : Fin K, if c' = c then g c' else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_; rcases eq_or_ne c' c with rfl | hne; · simp
  · have := Fin.val_ne_of_ne hne; simp [hne, show c.1 + 1 ≤ c'.1 ↔ c.1 ≤ c'.1 by omega]
private lemma merge_upd_step {K : ℕ} (c bFin b' : Fin K) (gp : Fin K → ℝ) (v : ℝ)
    (hgc : gp c = if bFin = b' then v else 0) (pNext : Fin K → ℝ) :
    Function.update pNext bFin (pNext bFin + v) b' +
      (∑ c' : Fin K, if c.1 + 1 ≤ c'.1 then gp c' else 0) =
      pNext b' + (∑ c' : Fin K, if c.1 ≤ c'.1 then gp c' else 0) := by
  rw [sum_ite_ge_succ c gp, hgc]; by_cases hbb' : bFin = b'
  · subst hbb'; simp [add_assoc]
  · simp [Function.update_of_ne (Ne.symm hbb'), hbb']

private def foldFinProg {α : Type*} : (K : ℕ) → α → (Fin K → α → RealRAMProg α) → RealRAMProg α
  | 0, acc, _ => .pure acc
  | K + 1, acc, step => (step 0 acc).bind fun acc' ↦ foldFinProg K acc' (fun j a ↦ step j.succ a)
private lemma foldFinProg_cost_det {α : Type*} : ∀ (K : ℕ) (acc : α)
    (step : Fin K → α → RealRAMProg α) (C : ℕ), (∀ j a, (step j a).IsDeterministic) →
    (∀ j a, (step j a).diagSizes = []) → (∀ j a, (step j a).arithCost ≤ C) →
    (foldFinProg K acc step).IsDeterministic ∧ (foldFinProg K acc step).diagSizes = [] ∧
      (foldFinProg K acc step).arithCost ≤ K * C
  | 0, _, _, _, _, _, _ => ⟨trivial, rfl, Nat.zero_le _⟩
  | K + 1, acc, step, C, hdet, hdg, hcost =>
      have ih := fun a ↦ foldFinProg_cost_det K a (fun j ↦ step j.succ) C
        (fun j ↦ hdet j.succ) (fun j ↦ hdg j.succ) (fun j ↦ hcost j.succ)
      ⟨RealRAMProg.isDeterministic_bind (hdet 0 acc) fun a ↦ (ih a).1,
        dg_bind_nil (hdg 0 acc) fun a ↦ (ih a).2.1,
        (RealRAMProg.arithCost_bind_const (step 0 acc) _ (K * C) fun a ↦ (ih a).2.2).trans
          (by have := hcost 0 acc; nlinarith)⟩
private lemma foldFinProg_runDet {α : Type*} : ∀ (K : ℕ) (Inv : ℕ → α → Prop) (acc : α)
    (step : Fin K → α → RealRAMProg α), (∀ j a, (step j a).IsDeterministic) →
    (∀ j a, Inv j.1 a → Inv (j.1 + 1) (step j a).runDet) → Inv 0 acc →
    Inv K (foldFinProg K acc step).runDet
  | 0, _, _, _, _, _, h0 => h0
  | K + 1, Inv, acc, step, hdet, hinv, h0 => by
      dsimp only [foldFinProg]; rw [RealRAMProg.runDet_bind (hdet 0 acc)]
      exact foldFinProg_runDet K (fun k a ↦ Inv (k + 1) a) (step 0 acc).runDet
        (fun j a ↦ step j.succ a) (fun j ↦ hdet j.succ) (fun j ↦ hinv j.succ) (hinv 0 acc h0)

private def maxFinProg (K : ℕ) (v : Fin K → ℝ) : RealRAMProg ℝ :=
  foldFinProg K 0 fun j acc ↦ .op2 .max acc (v j) .pure
private lemma maxFinProg_spec (K : ℕ) (v : Fin K → ℝ) (hv : ∀ j, 0 ≤ v j) :
    (maxFinProg K v).IsDeterministic ∧ (maxFinProg K v).diagSizes = [] ∧
      (maxFinProg K v).arithCost ≤ K ∧ (maxFinProg K v).runDet = ⨆ j : Fin K, v j := by
  let f (k : ℕ) (l : Fin K) := if l.1 < k then v l else 0
  have hbd (g : Fin K → ℝ) : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  have hcd := foldFinProg_cost_det K 0 (fun j acc ↦ RealRAMProg.op2 .max acc (v j) .pure) 1
    (fun _ _ ↦ trivial) (fun _ _ ↦ rfl) fun _ _ ↦ by rw [ac_op2, RealRAMProg.arithCost_pure]
  have hinv := foldFinProg_runDet K (fun k acc ↦ acc = ⨆ l : Fin K, f k l) 0
    (fun j acc ↦ RealRAMProg.op2 .max acc (v j) .pure) (fun _ _ ↦ trivial) (fun j acc hacc ↦ by
      have : Nonempty (Fin K) := ⟨j⟩
      have hgj : v j ≤ ⨆ l : Fin K, f (j.1 + 1) l := by
        simpa only [f, Nat.lt_succ_self, ↓reduceIte] using le_ciSup (hbd (f (j.1 + 1))) j
      rw [rd_op2, RealRAMProg.runDet_pure, evB_max, hacc]
      refine le_antisymm (max_le (ciSup_le fun l ↦ ?_) hgj) (ciSup_le fun l ↦ ?_)
      · by_cases h1 : l.1 < j.1
        · have hle := le_ciSup (hbd (f (j.1 + 1))) l
          have hfeq : f (j.1 + 1) l = f j.1 l := by
            simp only [f, h1, show l.1 < j.1 + 1 from by omega, ↓reduceIte]
          exact hfeq ▸ hle
        · simp only [f, h1, ↓reduceIte]; exact (hv j).trans hgj
      · by_cases hl : l.1 < j.1 + 1
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | heq
          · have hle := le_ciSup (hbd (f j.1)) l
            simp only [f, hlt, ↓reduceIte] at hle; simp only [f, hl, ↓reduceIte]
            exact hle.trans (le_max_left _ _)
          · obtain rfl : l = j := Fin.ext heq; simp only [f, hl, ↓reduceIte, le_max_right]
        · simp only [f, hl, ↓reduceIte]; exact (hv j).trans (le_max_right _ _))
    (by rcases Nat.eq_zero_or_pos K with rfl | hK; · simp
        · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; simp [f])
  refine ⟨hcd.1, hcd.2.1, hcd.2.2.trans_eq (mul_one K), hinv.trans ?_⟩
  congr 1; ext l; simp [f, l.2]

private def buildEndpointsStep (m : ℕ) (onePlusDel : ℝ) (j : Fin m)
    (s : ℝ × (Fin m → ℝ) × (Fin m → ℝ)) : RealRAMProg (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) :=
  if j.1 = 0 then .pure (s.1, Function.update s.2.1 j 1, Function.update s.2.2 j 1)
  else .op2 .sub 1 s.1 fun a ↦ .op2 .div 1 a fun inv ↦ .op2 .mul s.1 onePlusDel fun w' ↦
    .pure (w', Function.update s.2.1 j a, Function.update s.2.2 j inv)
private def buildEndpointsProg (m : ℕ) (γ onePlusDel : ℝ) :
    RealRAMProg ((Fin m → ℝ) × (Fin m → ℝ)) :=
  (foldFinProg m (γ, fun _ : Fin m ↦ (0 : ℝ), fun _ : Fin m ↦ (0 : ℝ))
    (buildEndpointsStep m onePlusDel)).map Prod.snd
private lemma buildEndpoints_fold_cd (m : ℕ) (γ onePlusDel : ℝ) :
    let init : ℝ × (Fin m → ℝ) × (Fin m → ℝ) := (γ, fun _ ↦ 0, fun _ ↦ 0)
    (foldFinProg m init (buildEndpointsStep m onePlusDel)).IsDeterministic ∧
      (foldFinProg m init (buildEndpointsStep m onePlusDel)).diagSizes = [] ∧
      (foldFinProg m init (buildEndpointsStep m onePlusDel)).arithCost ≤ m * 3 :=
  foldFinProg_cost_det m _ (buildEndpointsStep m onePlusDel) 3
    (fun _ _ ↦ by dsimp only [buildEndpointsStep]; split_ifs <;> trivial)
    (fun _ _ ↦ by dsimp only [buildEndpointsStep]; split_ifs <;> rfl)
    fun _ _ ↦ by dsimp only [buildEndpointsStep]; split_ifs <;> simp [ac_op2]
private lemma buildEndpointsProg_cost_det (m : ℕ) (γ onePlusDel : ℝ) :
    (buildEndpointsProg m γ onePlusDel).IsDeterministic ∧
      (buildEndpointsProg m γ onePlusDel).diagSizes = [] ∧
      (buildEndpointsProg m γ onePlusDel).arithCost ≤ 3 * m :=
  have h := buildEndpoints_fold_cd m γ onePlusDel
  ⟨RealRAMProg.isDeterministic_bind h.1 fun _ ↦ trivial, dg_bind_nil h.2.1 fun _ ↦ rfl,
    (ac_map_le Prod.snd _).trans (h.2.2.trans (by omega))⟩
private lemma buildEndpointsProg_spec (m : ℕ) {γ δ : ℝ} (hm : m = gdNumSteps γ δ) :
    (buildEndpointsProg m γ (1 + δ)).IsDeterministic ∧
      (buildEndpointsProg m γ (1 + δ)).diagSizes = [] ∧
      (buildEndpointsProg m γ (1 + δ)).arithCost ≤ 3 * m ∧
      ∀ j : Fin m, (buildEndpointsProg m γ (1 + δ)).runDet.1 j = gdEndpoint γ δ j.1 ∧
        (buildEndpointsProg m γ (1 + δ)).runDet.2 j = 1 / gdEndpoint γ δ j.1 := by
  have hcd := buildEndpointsProg_cost_det m γ (1 + δ)
  have hinv := foldFinProg_runDet m (fun k s ↦ (k = 0 → s.1 = γ) ∧
      (1 ≤ k → s.1 = (1 + δ) ^ (k - 1) * γ) ∧ ∀ j : Fin m, j.1 < k →
        s.2.1 j = gdEndpoint γ δ j.1 ∧ s.2.2 j = 1 / gdEndpoint γ δ j.1)
    (γ, fun _ : Fin m ↦ (0 : ℝ), fun _ : Fin m ↦ (0 : ℝ)) (buildEndpointsStep m (1 + δ))
    (fun _ _ ↦ by dsimp only [buildEndpointsStep]; split_ifs <;> trivial)
    (fun j ⟨w, aTbl, invTbl⟩ ⟨hw0, hw1, htbl⟩ ↦ by
      dsimp only at hw0 hw1 htbl; dsimp only [buildEndpointsStep]; by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, RealRAMProg.runDet_pure]
        exact ⟨fun h ↦ by omega, fun _ ↦ by rw [hw0 hj0]; simp, fun j' _ ↦ by
          obtain rfl : j' = j := Fin.ext (by omega); simp [hj0]⟩
      · simp only [hj0, ↓reduceIte, rd_op2, evB_sub, evB_div, evB_mul, RealRAMProg.runDet_pure]
        have hw_eq := hw1 (Nat.one_le_iff_ne_zero.mpr hj0); refine ⟨fun h ↦ by omega, fun _ ↦ ?_,
          fun j' hj' ↦ ?_⟩
        · rw [hw_eq, Nat.add_sub_cancel, show (1 + δ) ^ (j.1 - 1) * γ * (1 + δ) =
            (1 + δ) ^ (j.1 - 1) * (1 + δ) * γ by ring, ← pow_succ,
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)]
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | heq
          · simpa only [Function.update_of_ne (Fin.ne_of_val_ne hlt.ne)] using htbl j' hlt
          · obtain rfl : j' = j := Fin.ext heq; simp only [Function.update_self]
            have hgd : gdEndpoint γ δ j'.1 = 1 - w := by
              rw [gdEndpoint_of_ne_zero_of_lt hj0 (hm ▸ j'.2), hw_eq]
            exact ⟨hgd.symm, by rw [hgd, one_div]⟩)
    ⟨fun _ ↦ rfl, fun h ↦ by omega, fun _ h ↦ by omega⟩
  refine ⟨hcd.1, hcd.2.1, hcd.2.2, fun j ↦ ?_⟩
  dsimp only [buildEndpointsProg]; rw [rd_map Prod.snd (buildEndpoints_fold_cd m γ (1 + δ)).1]
  exact hinv.2.2 j j.2

private lemma gdEndpoint_antitone {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ gdNumSteps γ δ) : gdEndpoint γ δ k ≤ gdEndpoint γ δ j :=
  (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (gdEndpoint_strictAnti hγ₀ hγ₁ hδ₀ h hk).le
private lemma gdCellOrderEquiv_gdCellIndex_mono {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hδ₀ : 0 < δ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ r₁) ≤
      gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ r₂) := by
  by_contra hlt; push Not at hlt
  linarith [gdCellSet_lt_of_gdCellOrderEquiv_lt hγ₀ hγ₁ hδ₀ hlt
    ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ (hr₁.trans h) _).mpr rfl)
    ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hr₁ _).mpr rfl)]

private def inCellProg (m : ℕ) (aTbl invTbl : Fin m → ℝ) (b : ℕ) (r : ℝ) : RealRAMProg Bool :=
  if _ : b < m then
    .op2 .lt r (aTbl ⟨m - 1 - b, by omega⟩) fun flg ↦ .pure (if flg = 1 then true else false)
  else if b = m then .op2 .le r 1 fun flg ↦ .pure (if flg = 1 then true else false)
  else if _ : b < 2 * m then
    .op2 .le r (invTbl ⟨b - m, by omega⟩) fun flg ↦ .pure (if flg = 1 then true else false)
  else .pure true
private lemma inCellProg_cost_det (m : ℕ) (aTbl invTbl : Fin m → ℝ) (b : ℕ) (r : ℝ) :
    (inCellProg m aTbl invTbl b r).IsDeterministic ∧ (inCellProg m aTbl invTbl b r).diagSizes = [] ∧
      (inCellProg m aTbl invTbl b r).arithCost ≤ 1 := by
  dsimp only [inCellProg]
  split_ifs <;> exact ⟨trivial, rfl, by simp only [ac_op2, RealRAMProg.arithCost_pure]; omega⟩
private lemma inCellProg_spec {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {aTbl invTbl : Fin (gdNumSteps γ δ) → ℝ} (htbl : ∀ j : Fin (gdNumSteps γ δ),
      aTbl j = gdEndpoint γ δ j.1 ∧ invTbl j = 1 / gdEndpoint γ δ j.1)
    {b : ℕ} (hb_le : b ≤ 2 * gdNumSteps γ δ) {r : ℝ} (hr : 0 ≤ r)
    (hle : b ≤ (gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ r)).1) :
    (inCellProg (gdNumSteps γ δ) aTbl invTbl b r).runDet = true ↔
      (gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ r)).1 = b := by
  set c := gdCellIndex γ δ r; set idx := gdCellOrderEquiv (gdNumSteps γ δ) c
  have hmem : r ∈ gdCellSet γ δ c := (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hr c).mpr rfl
  have hlow k' (hc : c = .low k') : idx.1 = gdNumSteps γ δ - 1 - k'.1 := by
    dsimp only [idx]; rw [hc, gdCellOrderEquiv_low]
  have heq1 (hc : c = .eqOne) : idx.1 = gdNumSteps γ δ := by
    dsimp only [idx]; rw [hc, gdCellOrderEquiv_eqOne]
  have hhigh k' (hc : c = .high k') : 1 < r ∧ 1 / gdEndpoint γ δ k'.1 < r := by
    have hlt : gdCellOrderEquiv (gdNumSteps γ δ) .eqOne <
        gdCellOrderEquiv (gdNumSteps γ δ) (.high k') := by
      rw [gdCellOrderEquiv_eqOne, gdCellOrderEquiv_high, Fin.lt_def]; dsimp; omega
    have hr1 := gdCellSet_lt_of_gdCellOrderEquiv_lt hγ₀ hγ₁ hδ₀ (hc ▸ hlt)
      (by rw [gdCellSet_eqOne]; exact Set.mem_singleton (1 : ℝ)) hmem
    have hmem' := hmem; rw [hc, gdCellSet_high] at hmem'; split_ifs at hmem'
    exacts [⟨hr1, hmem'.1⟩, ⟨hr1, hmem'⟩]
  dsimp only [inCellProg]; by_cases hb1 : b < gdNumSteps γ δ
  · simp only [hb1, ↓reduceDIte, rd_op2, RealRAMProg.runDet_pure, evB_lt_eq_true, (htbl _).1]
    refine ⟨fun hr_lt ↦ by_contra fun hne ↦ ?_, fun hidx ↦ ?_⟩
    · have hgt : b < idx.1 := lt_of_le_of_ne hle (Ne.symm hne); cases hc : c with
      | low k' => rw [hc, gdCellSet_low] at hmem; have := hlow k' hc; linarith [hmem.1, hr_lt,
          gdEndpoint_antitone hγ₀ hγ₁ hδ₀ (by omega : k'.1 + 1 ≤ gdNumSteps γ δ - 1 - b) (by omega)]
      | eqOne => rw [hc, gdCellSet_eqOne] at hmem; linarith
          [gdEndpoint_le_one hγ₀ hδ₀ (gdNumSteps γ δ - 1 - b), show r = 1 from hmem, hr_lt]
      | high k' =>
          linarith [(hhigh k' hc).1, gdEndpoint_le_one hγ₀ hδ₀ (gdNumSteps γ δ - 1 - b), hr_lt]
    · have hc_eq : c = .low ⟨gdNumSteps γ δ - 1 - b, by omega⟩ := (gdCellOrderEquiv _).injective
        (Fin.ext (by dsimp only [idx] at hidx; rw [hidx, gdCellOrderEquiv_low]; dsimp only; omega))
      rw [hc_eq, gdCellSet_low] at hmem; exact hmem.2
  · simp only [hb1, ↓reduceDIte]; by_cases hbm : b = gdNumSteps γ δ
    · simp only [hbm, ↓reduceIte, rd_op2, RealRAMProg.runDet_pure, evB_le_eq_true]
      refine ⟨fun hr1 ↦ by_contra fun hne ↦ ?_, fun hidx ↦ ?_⟩
      · have hlt : gdNumSteps γ δ < idx.1 := lt_of_le_of_ne (hbm ▸ hle) (Ne.symm (hbm ▸ hne))
        cases hc : c with
        | low k' => have := hlow k' hc; omega
        | eqOne => have := heq1 hc; omega
        | high k' => linarith [(hhigh k' hc).1]
      · have hc_eq : c = .eqOne := (gdCellOrderEquiv _).injective
          (Fin.ext (by dsimp only [idx] at hidx; rw [hidx, gdCellOrderEquiv_eqOne]))
        rw [hc_eq, gdCellSet_eqOne] at hmem; exact le_of_eq hmem
    · simp only [hbm, ↓reduceIte]; by_cases hb2 : b < 2 * gdNumSteps γ δ
      · simp only [hb2, ↓reduceDIte, rd_op2, RealRAMProg.runDet_pure, evB_le_eq_true, (htbl _).2]
        refine ⟨fun hr_le ↦ by_contra fun hne ↦ ?_, fun hidx ↦ ?_⟩
        · have hgt : b < idx.1 := lt_of_le_of_ne hle (Ne.symm hne); cases hc : c with
          | low k' => have := hlow k' hc; omega
          | eqOne => have := heq1 hc; omega
          | high k' =>
              dsimp only [idx] at hgt; rw [hc, gdCellOrderEquiv_high, Fin.val_mk] at hgt
              linarith [(hhigh k' hc).2, hr_le, one_div_le_one_div_of_le
                (gdEndpoint_pos hγ₀ hγ₁ hδ₀ k'.2)
                (gdEndpoint_antitone hγ₀ hγ₁ hδ₀ (by omega : b - gdNumSteps γ δ ≤ k'.1) k'.2.le)]
        · have hc_eq : c = .high ⟨b - gdNumSteps γ δ - 1, by omega⟩ :=
            (gdCellOrderEquiv _).injective (Fin.ext (by
              dsimp only [idx] at hidx; rw [hidx, gdCellOrderEquiv_high]; dsimp only; omega))
          rw [hc_eq, gdCellSet_high] at hmem; simp only [show (⟨b - gdNumSteps γ δ - 1, by omega⟩ :
            Fin (gdNumSteps γ δ)).1 + 1 < gdNumSteps γ δ by dsimp; omega, ↓reduceIte] at hmem
          rw [show b - gdNumSteps γ δ - 1 + 1 = b - gdNumSteps γ δ by omega] at hmem; exact hmem.2
      · simp only [hb2, ↓reduceDIte, RealRAMProg.runDet_pure, true_iff]; have := idx.2; omega

private def mergeTwoPtrAux (m : ℕ) (aTbl invTbl : Fin m → ℝ)
    (pPrev qPrev : Fin (2 * m + 1) → ℝ) (pa qa rat : ℝ) : ℕ → ℕ → ℕ →
    (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ) →
      RealRAMProg ((Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ))
  | 0, _, _, acc => .pure acc
  | fuel + 1, c, b, (pNext, qNext) =>
      if hc : c < 2 * m + 1 then let cFin : Fin (2 * m + 1) := ⟨c, hc⟩
        .op2 .le (qPrev cFin) 0 fun flg ↦ if flg = 1 then
          mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa rat fuel (c + 1) b (pNext, qNext)
        else .op2 .div (pPrev cFin) (qPrev cFin) fun mean ↦ .op2 .mul mean rat fun r ↦
          (inCellProg m aTbl invTbl b r).bind fun ok ↦ if ok then
            let bFin : Fin (2 * m + 1) := ⟨min b (2 * m), by omega⟩
            .op2 .mul pa (pPrev cFin) fun dp ↦ .op2 .mul qa (qPrev cFin) fun dq ↦
              .op2 .add (pNext bFin) dp fun np ↦ .op2 .add (qNext bFin) dq fun nq ↦
                mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa rat fuel (c + 1) b
                  (Function.update pNext bFin np, Function.update qNext bFin nq)
          else mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa rat fuel c (b + 1) (pNext, qNext)
      else .pure (pNext, qNext)

private lemma mergeTwoPtrAux_cost_det (m : ℕ) (aTbl invTbl : Fin m → ℝ)
    (pPrev qPrev : Fin (2 * m + 1) → ℝ) (pa qa rat : ℝ) : ∀ fuel c b acc,
      (mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa rat fuel c b acc).IsDeterministic ∧
      (mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa rat fuel c b acc).diagSizes = [] ∧
      (mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa rat fuel c b acc).arithCost ≤ 8 * fuel
  | 0, _, _, _ => ⟨trivial, rfl, Nat.zero_le _⟩
  | fuel + 1, c, b, (pNext, qNext) => by
      dsimp only [mergeTwoPtrAux]; split_ifs with hc; swap; · exact ⟨trivial, rfl, Nat.zero_le _⟩
      have ih1 a := mergeTwoPtrAux_cost_det m aTbl invTbl pPrev qPrev pa qa rat fuel (c + 1) b a
      have ih3 := mergeTwoPtrAux_cost_det m aTbl invTbl pPrev qPrev pa qa rat fuel c (b + 1)
        (pNext, qNext)
      have hin := inCellProg_cost_det m aTbl invTbl b
      let r := (pPrev ⟨c, hc⟩ / qPrev ⟨c, hc⟩) * rat
      refine ⟨?_, ?_, ?_⟩
      · rw [det_op2]; split_ifs; · exact (ih1 _).1
        · rw [det_op2, det_op2]; exact RealRAMProg.isDeterministic_bind (hin _).1 fun ok ↦ by
            split_ifs; · simp only [det_op2]; exact (ih1 _).1
            · exact ih3.1
      · rw [dg_op2]; split_ifs; · exact (ih1 _).2.1
        · rw [dg_op2, dg_op2]; exact dg_bind_nil (hin _).2.1 fun ok ↦ by
            split_ifs; · simp only [dg_op2]; exact (ih1 _).2.1
            · exact ih3.2.1
      · rw [ac_op2]; split_ifs; · have := (ih1 (pNext, qNext)).2.2; omega
        · rw [ac_op2, ac_op2, evB_div, evB_mul]
          trans 1 + (1 + (1 + ((inCellProg m aTbl invTbl b r).arithCost + (4 + 8 * fuel))))
          · apply Nat.add_le_add_left; apply Nat.add_le_add_left; apply Nat.add_le_add_left
            apply RealRAMProg.arithCost_bind_const; intro ok; cases ok
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih3.2.2.trans (by omega)
            · simp only [↓reduceIte, ac_op2]; trans 1 + (1 + (1 + (1 + 8 * fuel)))
              · apply Nat.add_le_add_left; apply Nat.add_le_add_left
                apply Nat.add_le_add_left; apply Nat.add_le_add_left; exact (ih1 _).2.2
              · omega
          · have := (hin r).2.2; omega

private lemma mergeTwoPtrAux_runDet {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {aTbl invTbl : Fin (gdNumSteps γ δ) → ℝ} (htbl : ∀ j : Fin (gdNumSteps γ δ),
      aTbl j = gdEndpoint γ δ j.1 ∧ invTbl j = 1 / gdEndpoint γ δ j.1)
    {pPrev qPrev : Fin (2 * gdNumSteps γ δ + 1) → ℝ} (hpPrev : ∀ c, 0 ≤ pPrev c)
    (hmean : ∀ {c₁ c₂ : Fin (2 * gdNumSteps γ δ + 1)}, c₁ < c₂ → 0 < qPrev c₁ → 0 < qPrev c₂ →
      pPrev c₁ / qPrev c₁ < pPrev c₂ / qPrev c₂) {pa qa : ℝ} (hpa : 0 ≤ pa) (hqa : 0 < qa) :
    let m := gdNumSteps γ δ; let idx := fun r ↦ gdCellOrderEquiv m (gdCellIndex γ δ r)
    ∀ fuel c b (pNext qNext : Fin (2 * m + 1) → ℝ),
      c ≤ 2 * m + 1 → b ≤ 2 * m → (2 * m + 1 - c) + (2 * m - b) ≤ fuel →
      (∀ c' : Fin (2 * m + 1), c ≤ c'.1 → 0 < qPrev c' →
        b ≤ (idx ((pPrev c' / qPrev c') * (pa / qa))).1) → ∀ b' : Fin (2 * m + 1),
        (mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa (pa / qa) fuel c b (pNext, qNext)).runDet.1
          b' = pNext b' + (∑ c' : Fin (2 * m + 1), if c ≤ c'.1 then (if 0 < qPrev c' ∧
            idx ((pPrev c' / qPrev c') * (pa / qa)) = b' then pa * pPrev c' else 0) else 0) ∧
        (mergeTwoPtrAux m aTbl invTbl pPrev qPrev pa qa (pa / qa) fuel c b (pNext, qNext)).runDet.2
          b' = qNext b' + (∑ c' : Fin (2 * m + 1), if c ≤ c'.1 then (if 0 < qPrev c' ∧
            idx ((pPrev c' / qPrev c') * (pa / qa)) = b' then qa * qPrev c' else 0) else 0)
  | 0, c, b, pNext, qNext, hc, _, hfuel, _, b' => by
      have hce : c = 2 * gdNumSteps γ δ + 1 := by omega
      dsimp only [mergeTwoPtrAux, RealRAMProg.runDet_pure]; refine ⟨?_, ?_⟩ <;>
        exact (add_eq_left.mpr <| Finset.sum_eq_zero fun c' _ ↦
          ite_eq_right_iff.mpr fun h ↦ by have := c'.2; omega).symm
  | fuel + 1, c, b, pNext, qNext, hc, hb, hfuel, hmono, b' => by
      dsimp only [mergeTwoPtrAux]; by_cases hc_lt : c < 2 * gdNumSteps γ δ + 1; swap
      · simp only [hc_lt, ↓reduceDIte, RealRAMProg.runDet_pure]
        have hce : c = 2 * gdNumSteps γ δ + 1 := by omega
        refine ⟨?_, ?_⟩ <;> exact (add_eq_left.mpr <| Finset.sum_eq_zero fun c' _ ↦
          ite_eq_right_iff.mpr fun h ↦ by have := c'.2; omega).symm
      simp only [hc_lt, ↓reduceDIte]; rw [rd_op2, ite_le_zero_eq_one]
      let cFin : Fin (2 * gdNumSteps γ δ + 1) := ⟨c, hc_lt⟩
      by_cases hqc : qPrev ⟨c, hc_lt⟩ ≤ 0
      · simp only [hqc, ↓reduceIte]
        have ih := mergeTwoPtrAux_runDet hγ₀ hγ₁ hδ₀ htbl hpPrev hmean hpa hqa fuel (c + 1) b
          pNext qNext (by omega) hb (by omega) (fun c' hc' ↦ hmono c' (by omega)) b'
        refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩ <;> [rw [add_right_inj, sum_ite_ge_succ cFin];
          rw [add_right_inj, sum_ite_ge_succ cFin]] <;>
          simp only [cFin, not_lt.mpr hqc, false_and, ↓reduceIte, zero_add]
      have hqc_pos : 0 < qPrev cFin := lt_of_not_ge hqc
      simp only [hqc, ↓reduceIte, rd_op2, evB_div, evB_mul]
      rw [RealRAMProg.runDet_bind (inCellProg_cost_det _ _ _ _ _).1]
      have hr_nn : 0 ≤ (pPrev cFin / qPrev cFin) * (pa / qa) :=
        mul_nonneg (div_nonneg (hpPrev cFin) hqc_pos.le) (div_nonneg hpa hqa.le)
      have hic := inCellProg_spec hγ₀ hγ₁ hδ₀ htbl hb hr_nn (hmono cFin (le_refl c) hqc_pos)
      split_ifs with hok
      · simp only [rd_op2, evB_mul, evB_add]
        let bFin : Fin (2 * gdNumSteps γ δ + 1) := ⟨min b (2 * gdNumSteps γ δ), by omega⟩
        have hbFin : gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ
            ((pPrev cFin / qPrev cFin) * (pa / qa))) = bFin :=
          Fin.ext ((hic.mp hok).trans (Nat.min_eq_left hb).symm)
        have ih := mergeTwoPtrAux_runDet hγ₀ hγ₁ hδ₀ htbl hpPrev hmean hpa hqa fuel (c + 1) b
          (Function.update pNext bFin (pNext bFin + pa * pPrev cFin))
          (Function.update qNext bFin (qNext bFin + qa * qPrev cFin))
          (by omega) hb (by omega) (fun c' hc' ↦ hmono c' (by omega)) b'
        refine ⟨ih.1.trans (merge_upd_step cFin bFin b' _ (pa * pPrev cFin) ?_ pNext),
          ih.2.trans (merge_upd_step cFin bFin b' _ (qa * qPrev cFin) ?_ qNext)⟩ <;>
          simp only [cFin, hqc_pos, true_and, hbFin]
      · have hlt := lt_of_le_of_ne (hmono cFin (le_refl c) hqc_pos)
          (Ne.symm (mt hic.mpr (by simpa [cFin] using hok)))
        refine mergeTwoPtrAux_runDet hγ₀ hγ₁ hδ₀ htbl hpPrev hmean hpa hqa fuel c (b + 1)
          pNext qNext hc (by omega) (by omega) (fun c' hc' hq' ↦ ?_) b'
        rcases eq_or_lt_of_le hc' with hceq | hclt
        · obtain rfl : c' = cFin := Fin.ext hceq.symm; exact Nat.succ_le_of_lt hlt
        · exact (Nat.succ_le_of_lt hlt).trans (gdCellOrderEquiv_gdCellIndex_mono hγ₀ hγ₁ hδ₀
            hr_nn (mul_le_mul_of_nonneg_right (hmean hclt hqc_pos hq').le (div_nonneg hpa hqa.le)))

private def stepCellMassesStep {M : ℕ} (pk qk : Fin M → ℝ) (m : ℕ) (aTbl invTbl : Fin m → ℝ)
    (pPrev qPrev : Fin (2 * m + 1) → ℝ) (a : Fin M)
    (pq : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) :
    RealRAMProg ((Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) :=
  .op2 .le (qk a) 0 fun flg ↦ if flg = 1 then .pure pq else .op2 .div (pk a) (qk a) fun rat ↦
    mergeTwoPtrAux m aTbl invTbl pPrev qPrev (pk a) (qk a) rat (2 * (2 * m + 1)) 0 0 pq
private def stepCellMassesProg {M : ℕ} (pk qk : Fin M → ℝ) (m : ℕ) (aTbl invTbl : Fin m → ℝ)
    (pPrev qPrev : Fin (2 * m + 1) → ℝ) :
    RealRAMProg ((Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) :=
  foldFinProg M (fun _ ↦ 0, fun _ ↦ 0) (stepCellMassesStep pk qk m aTbl invTbl pPrev qPrev)
private lemma stepCellMassesStep_det {M : ℕ} (pk qk : Fin M → ℝ) (m : ℕ) (aTbl invTbl : Fin m → ℝ)
    (pPrev qPrev : Fin (2 * m + 1) → ℝ) (a : Fin M)
    (pq : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) :
    (stepCellMassesStep pk qk m aTbl invTbl pPrev qPrev a pq).IsDeterministic := by
  dsimp only [stepCellMassesStep]; rw [det_op2]; split_ifs; · trivial
  · rw [det_op2]; exact (mergeTwoPtrAux_cost_det m aTbl invTbl pPrev qPrev _ _ _ _ _ _ _).1
private lemma stepCellMassesProg_cost_det {M : ℕ} (pk qk : Fin M → ℝ) (m : ℕ)
    (aTbl invTbl : Fin m → ℝ) (pPrev qPrev : Fin (2 * m + 1) → ℝ) :
    (stepCellMassesProg pk qk m aTbl invTbl pPrev qPrev).IsDeterministic ∧
      (stepCellMassesProg pk qk m aTbl invTbl pPrev qPrev).diagSizes = [] ∧
      (stepCellMassesProg pk qk m aTbl invTbl pPrev qPrev).arithCost ≤ M * (18 * (2 * m + 1)) :=
  foldFinProg_cost_det M _ (stepCellMassesStep pk qk m aTbl invTbl pPrev qPrev) (18 * (2 * m + 1))
    (stepCellMassesStep_det pk qk m aTbl invTbl pPrev qPrev) (fun _ _ ↦ by
      dsimp only [stepCellMassesStep]; rw [dg_op2]; split_ifs; · rfl
      · rw [dg_op2]; exact (mergeTwoPtrAux_cost_det m _ _ _ _ _ _ _ _ _ _ _).2.1)
    (fun a pq ↦ by
      dsimp only [stepCellMassesStep]; rw [ac_op2]; split_ifs
      · simp only [RealRAMProg.arithCost_pure]; omega
      · rw [ac_op2, evB_div]; have := (mergeTwoPtrAux_cost_det m aTbl invTbl pPrev qPrev (pk a)
          (qk a) (pk a / qk a) (2 * (2 * m + 1)) 0 0 pq).2.2; omega)
private lemma stepCellMassesProg_runDet {M : ℕ} {pk qk : Fin M → ℝ}
    (hpk : ∀ a, 0 ≤ pk a) (_hqk : ∀ a, 0 ≤ qk a) {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hδ₀ : 0 < δ) {aTbl invTbl : Fin (gdNumSteps γ δ) → ℝ} (htbl : ∀ j : Fin (gdNumSteps γ δ),
      aTbl j = gdEndpoint γ δ j.1 ∧ invTbl j = 1 / gdEndpoint γ δ j.1)
    {pPrev qPrev : Fin (2 * gdNumSteps γ δ + 1) → ℝ} (hpPrev : ∀ c, 0 ≤ pPrev c)
    (hmean : ∀ {c₁ c₂ : Fin (2 * gdNumSteps γ δ + 1)}, c₁ < c₂ → 0 < qPrev c₁ → 0 < qPrev c₂ →
      pPrev c₁ / qPrev c₁ < pPrev c₂ / qPrev c₂) :
    let m := gdNumSteps γ δ; let idx := fun r ↦ gdCellOrderEquiv m (gdCellIndex γ δ r)
    let prog := stepCellMassesProg pk qk m aTbl invTbl pPrev qPrev
    ∀ b, prog.runDet.1 b = (∑ a : Fin M, if 0 < qk a then ∑ c : Fin (2 * m + 1),
        if 0 < qPrev c ∧ idx ((pPrev c / qPrev c) * (pk a / qk a)) = b then pk a * pPrev c else 0
        else 0) ∧
      prog.runDet.2 b = (∑ a : Fin M, if 0 < qk a then ∑ c : Fin (2 * m + 1),
        if 0 < qPrev c ∧ idx ((pPrev c / qPrev c) * (pk a / qk a)) = b then qk a * qPrev c else 0
        else 0) := by
  dsimp only; intro b; let m := gdNumSteps γ δ
  let idx := fun r ↦ gdCellOrderEquiv m (gdCellIndex γ δ r)
  let term : (Fin M → ℝ) → (Fin (2 * m + 1) → ℝ) → Fin M → Fin (2 * m + 1) → ℝ :=
    fun f g a b' ↦ if 0 < qk a then ∑ c : Fin (2 * m + 1),
      if 0 < qPrev c ∧ idx ((pPrev c / qPrev c) * (pk a / qk a)) = b' then f a * g c else 0 else 0
  have hinv := foldFinProg_runDet (α := (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) M
    (fun s pq ↦ ∀ b', pq.1 b' = (∑ a : Fin M, if a.1 < s then term pk pPrev a b' else 0) ∧
      pq.2 b' = (∑ a : Fin M, if a.1 < s then term qk qPrev a b' else 0))
    (fun _ ↦ 0, fun _ ↦ 0) (stepCellMassesStep pk qk m aTbl invTbl pPrev qPrev)
    (stepCellMassesStep_det pk qk m aTbl invTbl pPrev qPrev) (fun a pq hPQ ↦ by
      dsimp only [stepCellMassesStep]; rw [rd_op2, ite_le_zero_eq_one]
      by_cases ha : qk a ≤ 0
      · simp only [ha, ↓reduceIte, RealRAMProg.runDet_pure]; intro b'
        have hz (f g) : term f g a b' = 0 := by simp [term, not_lt.mpr ha]
        exact ⟨by rw [(hPQ b').1, ← sum_ite_lt_succ_of a (fun a' ↦ term pk pPrev a' b'), hz,
          add_zero], by rw [(hPQ b').2, ← sum_ite_lt_succ_of a (fun a' ↦ term qk qPrev a' b'),
          hz, add_zero]⟩
      · have ha_pos : 0 < qk a := lt_of_not_ge ha; simp only [ha, ↓reduceIte, rd_op2, evB_div]
        have hm := mergeTwoPtrAux_runDet hγ₀ hγ₁ hδ₀ htbl hpPrev hmean (hpk a) ha_pos
          (2 * (2 * m + 1)) 0 0 pq.1 pq.2 (Nat.zero_le _) (Nat.zero_le _) (by omega)
          (fun _ _ _ ↦ Nat.zero_le _)
        intro b'; obtain ⟨hm1, hm2⟩ := hm b'; simp only [Nat.zero_le, ↓reduceIte] at hm1 hm2
        exact ⟨hm1.trans <| by rw [(hPQ b').1, ← sum_ite_lt_succ_of a
            (fun a' ↦ term pk pPrev a' b')]; simp [term, m, idx, ha_pos],
          hm2.trans <| by rw [(hPQ b').2, ← sum_ite_lt_succ_of a
            (fun a' ↦ term qk qPrev a' b')]; simp [term, m, idx, ha_pos]⟩)
    (fun _ ↦ ⟨by simp, by simp⟩)
  obtain ⟨hp, hq⟩ := hinv b
  exact ⟨hp.trans (Finset.sum_congr rfl fun a _ ↦ by simp [term, m, idx, a.2]),
    hq.trans (Finset.sum_congr rfl fun a _ ↦ by simp [term, m, idx, a.2])⟩

end DeterministicDP

/-! ### 4. Main Deterministic `RealRAMProg` Algorithm and Complexity (`lem:alg1`) -/

section DisProdTVDet

private def coordTVProg {M : ℕ} (pi qi : Fin M → ℝ) : RealRAMProg ℝ :=
  (sumFinProg M fun a ↦ .op2 .sub (pi a) (qi a) fun d ↦ .op1 .abs d .pure).bind fun s ↦
    .op2 .mul (1 / 2) s .pure
private lemma coordTVProg_spec {M : ℕ} {pi qi : Fin M → ℝ}
    (hp : ProbabilityTheory.IsProbDist pi) (hq : ProbabilityTheory.IsProbDist qi) :
    (coordTVProg pi qi).IsDeterministic ∧ (coordTVProg pi qi).diagSizes = [] ∧
      (coordTVProg pi qi).arithCost ≤ 3 * M + 1 ∧
      (coordTVProg pi qi).runDet = probTVDist hp.toPMF.toMeasure hq.toPMF.toMeasure := by
  have hs := sumFinProg_spec M (fun a ↦ .op2 .sub (pi a) (qi a) fun d ↦ .op1 .abs d .pure) 2
    fun _ ↦ ⟨trivial, rfl, by rw [ac_op2, ac_op1, RealRAMProg.arithCost_pure]⟩
  refine ⟨RealRAMProg.isDeterministic_bind hs.1 fun _ ↦ trivial, dg_bind_nil hs.2.1 fun _ ↦ rfl,
    by dsimp only [coordTVProg]; rw [(det_bind_spec hs.1 _ fun _ ↦ True).2.1, ac_op2,
      RealRAMProg.arithCost_pure]; omega, by
    dsimp only [coordTVProg]; rw [RealRAMProg.runDet_bind hs.1, hs.2.2.2, rd_op2,
      RealRAMProg.runDet_pure, evB_mul, Finset.sum_congr rfl fun a _ ↦ by
        rw [rd_op2, rd_op1, RealRAMProg.runDet_pure, evB_sub, evU_abs], probTVDist_def,
      ← ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist, ProbabilityTheory.finTvDist_apply,
      hp.toProbDist_toPMF, hq.toProbDist_toPMF]⟩

private def tvSumDiffProg (K : ℕ) (pFin qFin : Fin K → ℝ) : RealRAMProg ℝ :=
  sumFinProg K fun b ↦ .op2 .sub (qFin b) (pFin b) fun df ↦ .op2 .max df 0 .pure
private lemma tvSumDiffProg_spec (K : ℕ) (pFin qFin : Fin K → ℝ) :
    (tvSumDiffProg K pFin qFin).IsDeterministic ∧ (tvSumDiffProg K pFin qFin).diagSizes = [] ∧
      (tvSumDiffProg K pFin qFin).arithCost ≤ K * 3 ∧
      (tvSumDiffProg K pFin qFin).runDet = ∑ b : Fin K, max (qFin b - pFin b) 0 := by
  have hs := sumFinProg_spec K (fun b ↦ RealRAMProg.op2 .sub (qFin b) (pFin b) fun df ↦
    RealRAMProg.op2 .max df 0 .pure) 2 fun _ ↦ ⟨trivial, rfl, by simp [ac_op2]⟩
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans (Finset.sum_congr rfl fun b _ ↦ by
    rw [rd_op2, rd_op2, RealRAMProg.runDet_pure, evB_sub, evB_max])⟩

private def disProdTVDetBody {n M : ℕ} (p q : Fin n → Fin M → ℝ) (γ onePlusDel : ℝ) (m : ℕ) :
    RealRAMProg ℝ :=
  (buildEndpointsProg m γ onePlusDel).bind fun tbl ↦
    let pq0 := (fun c : Fin (2 * m + 1) ↦ if c.1 = m then (1 : ℝ) else 0,
      fun c : Fin (2 * m + 1) ↦ if c.1 = m then (1 : ℝ) else 0)
    (foldFinProg n pq0 fun j pq ↦ stepCellMassesProg (p j) (q j) m tbl.1 tbl.2 pq.1 pq.2).bind
      fun pqFin ↦ tvSumDiffProg (2 * m + 1) pqFin.1 pqFin.2
private lemma disProdTVDetBody_cost_det {n M : ℕ} (p q : Fin n → Fin M → ℝ)
    (γ onePlusDel : ℝ) (m : ℕ) : (disProdTVDetBody p q γ onePlusDel m).IsDeterministic ∧
    (disProdTVDetBody p q γ onePlusDel m).diagSizes = [] ∧ (1 ≤ n → 2 ≤ M →
      (disProdTVDetBody p q γ onePlusDel m).arithCost ≤ 21 * n * M * (2 * m + 1)) := by
  have hbe := buildEndpointsProg_cost_det m γ onePlusDel
  let pq0 : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ) :=
    (fun c ↦ if c.1 = m then 1 else 0, fun c ↦ if c.1 = m then 1 else 0)
  have hsc (t : (Fin m → ℝ) × (Fin m → ℝ)) (j : Fin n)
      (pq : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) :=
    stepCellMassesProg_cost_det (p j) (q j) m t.1 t.2 pq.1 pq.2
  have hs t := foldFinProg_cost_det n pq0 _ (M * (18 * (2 * m + 1)))
    (fun j pq ↦ (hsc t j pq).1) (fun j pq ↦ (hsc t j pq).2.1) (fun j pq ↦ (hsc t j pq).2.2)
  refine ⟨RealRAMProg.isDeterministic_bind hbe.1 fun t ↦ RealRAMProg.isDeterministic_bind (hs t).1
    fun q ↦ (tvSumDiffProg_spec _ q.1 q.2).1, dg_bind_nil hbe.2.1 fun t ↦ dg_bind_nil (hs t).2.1
    fun q ↦ (tvSumDiffProg_spec _ q.1 q.2).2.1, fun hn hM ↦ ?_⟩
  have h1 := RealRAMProg.arithCost_bind_const (buildEndpointsProg m γ onePlusDel) _
    (n * (M * (18 * (2 * m + 1))) + (2 * m + 1) * 3) fun t ↦ (RealRAMProg.arithCost_bind_const _ _
      ((2 * m + 1) * 3) fun q ↦ (tvSumDiffProg_spec _ q.1 q.2).2.2.1).trans
      (Nat.add_le_add_right (hs t).2.2 _)
  dsimp only [pq0] at h1; dsimp only [disProdTVDetBody]; nlinarith [h1, hbe.2.2, show
    3 * m + (2 * m + 1) * 3 ≤ 3 * (n * M) * (2 * m + 1) by nlinarith [show 2 ≤ n * M by nlinarith]]

private lemma disProdTVDetBody_runDet {n M : ℕ} (hn : 1 ≤ n) {p q : Fin n → Fin M → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    (disProdTVDetBody p q γ (1 + δ) (gdNumSteps γ δ)).runDet =
      tvFunctional (discreteProdMeasure Q) (disProdYtilde P Q γ δ (n - 1)) := by
  let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF; let m := gdNumSteps γ δ
  obtain ⟨hbe_det, _, _, hbe_run⟩ := buildEndpointsProg_spec m (γ := γ) (δ := δ) rfl
  let tbl := (buildEndpointsProg m γ (1 + δ)).runDet
  let pqInit : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ) :=
    (fun c ↦ if c.1 = m then 1 else 0, fun c ↦ if c.1 = m then 1 else 0)
  have hsc j (pq : (Fin (2 * m + 1) → ℝ) × (Fin (2 * m + 1) → ℝ)) :=
    stepCellMassesProg_cost_det (p j) (q j) m tbl.1 tbl.2 pq.1 pq.2
  have hfold_det := (foldFinProg_cost_det n pqInit _ (M * (18 * (2 * m + 1)))
    (fun j pq ↦ (hsc j pq).1) (fun j pq ↦ (hsc j pq).2.1) (fun j pq ↦ (hsc j pq).2.2)).1
  have hinv := foldFinProg_runDet n (fun k pq ↦ k ≤ n ∧ (k = 0 → pq = pqInit) ∧ (1 ≤ k → ∀ b,
      pq.1 b = disProdCellP P Q γ δ (k - 1) b ∧ pq.2 b = disProdCellQ P Q γ δ (k - 1) b))
    pqInit (fun j pq ↦ stepCellMassesProg (p j) (q j) m tbl.1 tbl.2 pq.1 pq.2)
    (fun j pq ↦ (hsc j pq).1) (fun j pq ⟨_, hz, hs⟩ ↦ ⟨j.2, fun h ↦ by omega, fun _ b ↦ by
      by_cases hj0 : j.1 = 0
      · have hpq := hz hj0; have hp_eq := congrArg Prod.fst hpq; have hq_eq := congrArg Prod.snd hpq
        have hr := stepCellMassesProg_runDet (pPrev := pq.1) (qPrev := pq.2) (hp j).nonneg
          (hq j).nonneg hγ₀ hγ₁ hδ₀ hbe_run (fun c ↦ by rw [hp_eq]; dsimp [pqInit]; split_ifs <;>
            norm_num) (fun {c₁ c₂} hlt h1 h2 ↦ by
              rw [hq_eq] at h1 h2; dsimp [pqInit] at h1 h2; simp only [Fin.lt_def] at hlt
              split_ifs at h1 h2 <;> [omega; linarith; linarith; linarith]) b
        have hP0 := disProdCell_zero hn P Q (γ := γ) (δ := δ) b
        rw [Nat.add_sub_cancel, hj0, hr.1, hr.2, hP0.1, hP0.2, show j = ⟨0, hn⟩ from Fin.ext hj0,
          hp_eq, hq_eq]; dsimp only [P, Q]
        simp only [(hp _).toProbDist_toPMF, (hq _).toProbDist_toPMF]
        let cm : Fin (2 * m + 1) := ⟨m, by omega⟩
        refine ⟨Finset.sum_congr rfl fun a _ ↦ ?_, Finset.sum_congr rfl fun a _ ↦ ?_⟩ <;> (
          by_cases ha : 0 < q ⟨0, hn⟩ a
          · simp only [ha, true_and, ↓reduceIte]; rw [Finset.sum_eq_single cm (fun c _ hne ↦ by
              have hc : c.1 ≠ m := Fin.val_ne_of_ne hne; simp [pqInit, hc])
              (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [pqInit, cm]
          · simp [ha])
      · let i := j.1 - 1; have hi : i + 1 < n := (by have := j.2; omega)
        have hprev := hs (Nat.one_le_iff_ne_zero.mpr hj0)
        have hr := stepCellMassesProg_runDet (pPrev := pq.1) (qPrev := pq.2) (hp j).nonneg
          (hq j).nonneg hγ₀ hγ₁ hδ₀ hbe_run (fun c ↦ (hprev c).1 ▸
            disProdCellP_nonneg P Q hγ₀ hγ₁ hδ₀ (Nat.lt_of_succ_lt hi) c) (fun {c₁ c₂} hlt h1 h2 ↦
            by rw [(hprev c₁).1, (hprev c₁).2, (hprev c₂).1, (hprev c₂).2,
                 ← disProdCellMean_def, ← disProdCellMean_def]
               exact disProdCellMean_strictMono P Q hγ₀ hγ₁ hδ₀ (Nat.lt_of_succ_lt hi) hlt
                 ((hprev c₁).2 ▸ h1) ((hprev c₂).2 ▸ h2)) b
        have hP1 := disProdCell_succ P Q hγ₀ hγ₁ hδ₀ hi b
        rw [Nat.add_sub_cancel, show j.1 = i + 1 by dsimp only [i]; omega, hr.1, hr.2, hP1.1,
          hP1.2, show j = ⟨i + 1, hi⟩ from Fin.ext (by dsimp only [i]; omega)]
        dsimp only [P, Q, i] at hprev ⊢
        simp only [(hp _).toProbDist_toPMF, (hq _).toProbDist_toPMF]
        refine ⟨Finset.sum_congr rfl fun a _ ↦ ite_congr rfl (fun _ ↦ Finset.sum_congr rfl
          fun c _ ↦ ?_) (fun _ ↦ rfl), Finset.sum_congr rfl fun a _ ↦ ite_congr rfl
          (fun _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_) (fun _ ↦ rfl)⟩ <;>
            rw [disProdCellMean_def, (hprev c).1, (hprev c).2]⟩)
    ⟨Nat.zero_le n, fun _ ↦ rfl, fun h ↦ by omega⟩
  dsimp only [disProdTVDetBody]; rw [RealRAMProg.runDet_bind hbe_det, RealRAMProg.runDet_bind
    hfold_det, (tvSumDiffProg_spec (2 * m + 1) _ _).2.2.2,
    tvFunctional_disProdYtilde_eq_sum_max P Q hγ₀ hγ₁ hδ₀ (Nat.sub_lt hn Nat.one_pos)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [(hinv.2.2 hn b).1, (hinv.2.2 hn b).2]

private def disProdDetTail {n M : ℕ} (p q : Fin n → Fin M → ℝ) (ε Δ : ℝ) : RealRAMProg ℝ :=
  .op2 .le Δ 0 fun flg ↦ if flg = 1 then .pure 0 else
    .op2 .mul 2 (n : ℝ) fun twoN ↦ .op2 .mul ε Δ fun epsΔ ↦ .op2 .div epsΔ twoN fun γ ↦
      .op2 .div ε twoN fun δ ↦ .op2 .div 1 γ fun invγ ↦ .op1 .log invγ fun l1 ↦
        .op2 .add 1 δ fun onePlusDel ↦ .op1 .log onePlusDel fun l2 ↦
          .op2 .div l1 l2 fun qv ↦ .op1 .ceil qv fun cq ↦
            disProdTVDetBody p q γ onePlusDel (1 + Nat.ceil cq)
private lemma disProdDetTail_spec {n M : ℕ} (p q : Fin n → Fin M → ℝ) (ε Δ : ℝ) :
    (disProdDetTail p q ε Δ).IsDeterministic ∧ (disProdDetTail p q ε Δ).diagSizes = [] ∧
      (Δ ≤ 0 → (disProdDetTail p q ε Δ).arithCost = 1) ∧
      (0 < Δ → 1 ≤ n → 2 ≤ M → (disProdDetTail p q ε Δ).arithCost ≤ 11 + 21 * n * M *
        (2 * gdNumSteps (ε * Δ / (2 * (n : ℝ))) (ε / (2 * (n : ℝ))) + 1)) ∧
      (Δ ≤ 0 → (disProdDetTail p q ε Δ).runDet = 0) ∧ (0 < Δ → (disProdDetTail p q ε Δ).runDet =
        (disProdTVDetBody p q (ε * Δ / (2 * (n : ℝ))) (1 + ε / (2 * (n : ℝ)))
          (gdNumSteps (ε * Δ / (2 * (n : ℝ))) (ε / (2 * (n : ℝ))))).runDet) := by
  refine ⟨?_, ?_, fun hΔ0 ↦ ?_, fun hΔpos hn hM ↦ ?_, fun hΔ0 ↦ ?_, fun hΔpos ↦ ?_⟩ <;>
    dsimp only [disProdDetTail]
  · rw [det_op2]; split_ifs; exacts [trivial,
      by simp only [det_op2, det_op1]; exact (disProdTVDetBody_cost_det p q _ _ _).1]
  · rw [dg_op2]; split_ifs; exacts [rfl,
      by simp only [dg_op2, dg_op1]; exact (disProdTVDetBody_cost_det p q _ _ _).2.1]
  · rw [ac_op2, ite_le_zero_eq_one]; simp [hΔ0]
  · rw [ac_op2, ite_le_zero_eq_one]; simp only [not_le.mpr hΔpos, ↓reduceIte, ac_op2, ac_op1,
      evB_mul, evB_div, evB_add, evU_log, evU_ceil, nat_ceil_int_ceil_eq, ← gdNumSteps_def]
    have := (disProdTVDetBody_cost_det p q (ε * Δ / (2 * (n : ℝ))) (1 + ε / (2 * (n : ℝ)))
      (gdNumSteps (ε * Δ / (2 * (n : ℝ))) (ε / (2 * (n : ℝ))))).2.2 hn hM; omega
  · rw [rd_op2, ite_le_zero_eq_one]; simp [hΔ0]
  · rw [rd_op2, ite_le_zero_eq_one]; simp only [not_le.mpr hΔpos, ↓reduceIte, rd_op2, rd_op1,
      evB_mul, evB_div, evB_add, evU_log, evU_ceil, nat_ceil_int_ceil_eq, ← gdNumSteps_def]

/-- Deterministic Real-RAM dynamic programming algorithm computing a `(1 ± ε)`-multiplicative
approximation to
`d_TV(P, Q)` for product distributions `P, Q` on `Fin n → Fin M`. -/
def disProdTVDetProg {n M : ℕ} (p q : Fin n → Fin M → ℝ) (ε : ℝ) : RealRAMProg ℝ :=
  if _ : n = 0 then .pure 0 else if _ : M ≤ 1 then .pure 0 else
    (buildVecProg n fun i ↦ coordTVProg (p i) (q i)).bind fun d ↦
      (maxFinProg n d).bind (disProdDetTail p q ε)

/-- Full Real-RAM correctness and `O((M n^2 / ε) log M log(n / (ε d_TV(P, Q))))` runtime
specification of `disProdTVDetProg`. -/
theorem disProdTVDetProg_spec {n M : ℕ} {p q : Fin n → Fin M → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    let D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
    let Δ := ⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure
    let prog := disProdTVDetProg p q ε
    prog.IsDeterministic ∧ prog.diagSizes = [] ∧ IsDisProdTVApprox P Q ε prog.runDet ∧
      (0 < Δ → prog.runDet = tvFunctional (discreteProdMeasure Q)
        (disProdYtilde P Q (ε * Δ / (2 * (n : ℝ))) (ε / (2 * (n : ℝ))) (n - 1))) ∧
      (n = 0 ∨ M ≤ 1 → prog.arithCost = 0) ∧ (D = 0 → prog.arithCost ≤ 5 * n * M) ∧
      (1 ≤ n → 2 ≤ M → 0 < D → (prog.arithCost : ℝ) ≤
        100000 * ((M : ℝ) * (n : ℝ) ^ 2 / ε) * Real.log (M : ℝ) *
          (Real.log ((n : ℝ) / (ε * D)) + 1)) := by
  intro P Q D Δ prog; by_cases hn : n = 0
  · subst hn; dsimp only [prog, disProdTVDetProg]; simp only [↓reduceDIte]
    have hPQ : P = Q := funext fun i ↦ Fin.elim0 i
    exact ⟨trivial, rfl, by simp [isDisProdTVApprox_iff, hPQ], fun h ↦ by simp [Δ] at h,
      fun _ ↦ rfl, fun _ ↦ Nat.zero_le _, fun h ↦ by omega⟩
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn; by_cases hM : M ≤ 1
  · rcases Nat.lt_or_eq_of_le hM with hM0 | rfl
    · obtain rfl : M = 0 := (by omega)
      exact False.elim (Fin.elim0 (hp ⟨0, hn_pos⟩).nonempty.some)
    dsimp only [prog, disProdTVDetProg]; simp only [hn, ↓reduceDIte, le_refl]
    have hPQ : P = Q := funext fun i ↦ PMF.ext fun a ↦ by
      have h1 f (hf : ProbabilityTheory.IsProbDist f) : f a = 1 := by
        simpa [show a = 0 from Fin.ext (by omega)] using hf.sum_eq_one
      rw [(hp i).toPMF_apply, (hq i).toPMF_apply, h1 _ (hp i), h1 _ (hq i)]
    exact ⟨trivial, rfl, by simp [isDisProdTVApprox_iff, hPQ], fun h ↦ by simp [Δ, hPQ] at h,
      fun _ ↦ rfl, fun _ ↦ Nat.zero_le _, fun _ h ↦ by omega⟩
  have hM2 : 2 ≤ M := (by omega); let ctv i := coordTVProg (p i) (q i)
  let dVec i := probTVDist (P i).toMeasure (Q i).toMeasure
  have hcs i := coordTVProg_spec (hp i) (hq i)
  have hprog : prog = (buildVecProg n ctv).bind fun d ↦
      (maxFinProg n d).bind (disProdDetTail p q ε) := by
    dsimp only [prog, disProdTVDetProg, ctv]; simp only [hn, hM, ↓reduceDIte]
  have hbv_det := buildVecProg_det_spec n ctv fun i ↦ (hcs i).1
  have hbv_cost := buildVecProg_cost_spec n ctv (3 * M + 1) 0 fun i ↦
    ⟨(hcs i).2.1, (hcs i).2.2.1, le_of_eq (det_bind_spec (hcs i).1 .pure fun _ ↦ True).1⟩
  have hd_eq : (buildVecProg n ctv).runDet = dVec := by rw [hbv_det.2]; ext i; exact (hcs i).2.2.2
  have hm_spec := maxFinProg_spec n dVec fun _ ↦ probTVDist_nonneg _ _
  have hac_split : prog.arithCost = (buildVecProg n ctv).arithCost + (maxFinProg n dVec).arithCost +
      (disProdDetTail p q ε Δ).arithCost := by
    rw [hprog, (det_bind_spec hbv_det.1 _ fun _ ↦ True).2.1, hd_eq,
      (det_bind_spec hm_spec.1 _ fun _ ↦ True).2.1, hm_spec.2.2.2, Nat.add_assoc]
  have hrd_split : prog.runDet = (disProdDetTail p q ε Δ).runDet := by
    rw [hprog, RealRAMProg.runDet_bind hbv_det.1, hd_eq,
      RealRAMProg.runDet_bind hm_spec.1, hm_spec.2.2.2]
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hΔ_le1 : Δ ≤ 1 := ciSup_le fun _ ↦ probTVDist_le_one _ _
  have hΔ_leD : Δ ≤ D := sup_tv_le_prod hn_pos P Q
  have hD_le_nΔ : D ≤ (n : ℝ) * Δ := (probTVDist_discreteProdMeasure_le_sum P Q).trans <|
    (Finset.sum_le_sum fun i _ ↦ le_ciSup (Set.Finite.bddAbove (Set.finite_range dVec)) i).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have htail := disProdDetTail_spec p q ε Δ
  have hrun_pos : 0 < Δ → prog.runDet = tvFunctional (discreteProdMeasure Q)
      (disProdYtilde P Q (ε * Δ / (2 * (n : ℝ))) (ε / (2 * (n : ℝ))) (n - 1)) := fun hΔp ↦ by
    have hn_r : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn_pos)
    rw [hrd_split, htail.2.2.2.2.2 hΔp]; exact disProdTVDetBody_runDet hn_pos hp hq
      (by positivity) (gamma_lt_one hn_pos hε₁ hΔ_le1 hε₀ hΔp) (by positivity)
  have hm_cd (d : Fin n → ℝ) := foldFinProg_cost_det n 0 (fun j acc ↦
      RealRAMProg.op2 .max acc (d j) .pure) 1 (fun _ _ ↦ trivial) (fun _ _ ↦ rfl)
    fun _ _ ↦ by rw [ac_op2, RealRAMProg.arithCost_pure]
  refine ⟨?_, ?_, ?_, hrun_pos, fun h ↦ by omega, ?_, ?_⟩
  · rw [hprog]; exact RealRAMProg.isDeterministic_bind hbv_det.1 fun d ↦
      RealRAMProg.isDeterministic_bind (hm_cd d).1 fun _ ↦ (disProdDetTail_spec p q ε _).1
  · rw [hprog]; exact dg_bind_nil hbv_cost.1 fun d ↦ dg_bind_nil (hm_cd d).2.1 fun _ ↦
      (disProdDetTail_spec p q ε _).2.1
  · by_cases hΔ0 : Δ ≤ 0
    · have hD0 : D = 0 := le_antisymm (hD_le_nΔ.trans (mul_nonpos_of_nonneg_of_nonpos
          (Nat.cast_nonneg n) hΔ0)) (probTVDist_nonneg _ _)
      dsimp only [D] at hD0
      rw [isDisProdTVApprox_iff, hrd_split, htail.2.2.2.2.1 hΔ0, hD0]; norm_num
    · rw [hrun_pos (lt_of_not_ge hΔ0)]
      exact isDisProdTVApprox_disProdYtilde hn_pos P Q hε₀ hε₁ (lt_of_not_ge hΔ0)
  · intro hD0; have hΔ0 : Δ ≤ 0 := (by linarith)
    rw [hac_split, htail.2.2.1 hΔ0]; nlinarith [hbv_cost.2.1, hm_spec.2.2.1]
  · intro _ _ hD_pos
    have hΔ_pos : 0 < Δ := by_contra fun hle ↦ by
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (not_lt.mp hle); linarith
    set γ := ε * Δ / (2 * (n : ℝ)); set δ := ε / (2 * (n : ℝ)); set m := gdNumSteps γ δ
    let L := Real.log ((n : ℝ) / (ε * D)) + 1
    have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos; have hγ₀ : 0 < γ := (by positivity)
    have hM_r : (2 : ℝ) ≤ M := (by exact_mod_cast hM2); have hδ₀ : 0 < δ := (by positivity)
    have hγ₁ : γ < 1 := gamma_lt_one hn_pos hε₁ hΔ_le1 hε₀ hΔ_pos
    have hD1 : D ≤ 1 := probTVDist_le_one (discreteProdMeasure P) (discreteProdMeasure Q)
    have hcost_nat : prog.arithCost ≤ 23 * n * M * (2 * m + 1) := by
      have := two_le_gdNumSteps hγ₀ hγ₁ hδ₀; have : 2 ≤ n * M := by nlinarith
      rw [hac_split]; nlinarith [hbv_cost.2.1, hm_spec.2.2.1, htail.2.2.2.1 hΔ_pos hn_pos hM2]
    have hlogM : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹); rw [Real.log_inv] at h
      exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hM_r)
    have hlogδ : δ / 2 ≤ Real.log (1 + δ) := by
      have h1δ : 0 < 1 + δ := (by linarith); have hδh : δ < 1 / 2 :=
        (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ); rw [Real.log_inv] at hinv
      have hd : 1 - (1 + δ)⁻¹ - δ / 2 = δ * (1 - δ) / (2 * (1 + δ)) := by field_simp [h1δ.ne']; ring
      linarith [hd ▸ div_nonneg (mul_nonneg hδ₀.le (by linarith)) (by linarith)]
    have hlog_pos : 0 < Real.log ((n : ℝ) / (ε * D)) :=
      Real.log_pos <| (one_lt_div (by positivity)).mpr <| by nlinarith
    have hinvγ_le : 1 / γ ≤ 2 * ((n : ℝ) / (ε * D)) ^ 2 := by
      dsimp only [γ]; rw [one_div_div, div_pow, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : ε * D ≤ 1)
        (by positivity : 0 ≤ ε * D), mul_le_mul_of_nonneg_left hD_le_nΔ hε₀.le]
    have hlogγ : Real.log (1 / γ) ≤ 2 * L := by
      have h1 := Real.log_le_log (by positivity) hinvγ_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast at h1; dsimp [L]; linarith
    have hq_le : Real.log (1 / γ) / Real.log (1 + δ) ≤ 8 * ((n : ℝ) / ε) * L := by
      rw [div_le_iff₀ (by linarith)]
      have h_eq : 2 * L = 8 * ((n : ℝ) / ε) * L * (δ / 2) := by
        dsimp only [δ]; field_simp [hε₀.ne', (by linarith : (n : ℝ) ≠ 0)]; ring
      exact hlogγ.trans (h_eq.le.trans (mul_le_mul_of_nonneg_left hlogδ (by positivity)))
    have hm_bd : (2 * m + 1 : ℝ) ≤ 56 * ((n : ℝ) / ε) * L := by
      have := Nat.ceil_lt_add_one
        (div_nonneg (Real.log_nonneg (one_le_one_div hγ₀ hγ₁.le))
          (Real.log_pos (by linarith : 1 < 1 + δ)).le)
      have : (2 * m + 1 : ℝ) = 3 + 2 * (Nat.ceil (Real.log (1 / γ) / Real.log (1 + δ)) : ℝ) := by
        dsimp only [m]; rw [gdNumSteps_def]; push_cast; ring
      have : (1 : ℝ) ≤ (n : ℝ) / ε := (one_le_div hε₀).mpr (by linarith); nlinarith
    have hm1 : (prog.arithCost : ℝ) ≤ 1288 * ((M : ℝ) * (n : ℝ) ^ 2 / ε) * L :=
      (by exact_mod_cast hcost_nat : (prog.arithCost : ℝ) ≤ 23 * n * M * (2 * m + 1)).trans
        ((mul_le_mul_of_nonneg_left hm_bd (by positivity)).trans_eq (by ring))
    have hL_nn : 0 ≤ L := by dsimp [L]; linarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ (M : ℝ) * (n : ℝ) ^ 2 / ε) hL_nn]
end DisProdTVDet

end Papers.arxiv_2503_11099
