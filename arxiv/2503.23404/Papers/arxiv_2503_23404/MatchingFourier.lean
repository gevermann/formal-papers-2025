module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.MatchingCounting
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Analysis, Discrete Derivatives, and Level-`d` Projections on `Ω^{U, m}`

This module formalizes Subsections 4.1–4.3 from *Multi-Pass Streaming Lower Bounds for
Approximating Max-Cut* (`arXiv:2503.23404`, `global_hypercontractivity.tex:25-211`):

* Characters `χ_S` (`matchingChar`) and their orthonormality (Proposition 4.3, `prop:ortho_set`).
* Discrete derivatives `D_S[f]` (`discreteDeriv`), composition of derivatives
  (Lemma 4.6, `lem:derivatives-compose`), derivative-based globalness (`IsDerivGlobal`),
  inheritance under differentiation (Corollary 4.8, `cor:globalness-of-derivative`), and the
  implication from set-globalness to derivative-based globalness
  (Proposition 4.9, `prop:connecting-two-globalness`).
* Level-`d` subspaces `𝒞^{U, m, d}` (`levelSubspace`), orthogonal projections `P_𝒞^{=d}`
  (`levelProj`, Proposition 4.10 `prop:formula-of-projection`), derivatives of pure characters
  (Proposition 4.11, `prop:derivative-for-pure-functions`), and commutation of derivatives with
  projections (Lemma 4.12, `lem:derivative-projection-commute`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

section CharactersAndInnerProd

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Monomial evaluation `y^S = ∏_{e ∈ S} y_e` (`global_hypercontractivity.tex:26`). -/
def monomialEval {m : ℕ} (S : Finset (Edge U)) (y : LabeledMatching U m) : ℝ :=
  ∏ e ∈ S, (y.toFun e).toReal

/-- Formula for `monomialEval`. -/
theorem monomialEval_apply {m : ℕ} (S : Finset (Edge U)) (y : LabeledMatching U m) :
    monomialEval S y = ∏ e ∈ S, (y.toFun e).toReal := by rfl

/-- Matching character `χ_S(y) = Ψ(|U|, m, |S|)^{-1/2} y^S`
(`global_hypercontractivity.tex:25-28`, `def:characters`). -/
noncomputable def matchingChar {m : ℕ} (S : Finset (Edge U)) (y : LabeledMatching U m) : ℝ :=
  (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) * monomialEval S y

/-- Formula for `matchingChar`. -/
theorem matchingChar_apply {m : ℕ} (S : Finset (Edge U)) (y : LabeledMatching U m) :
    matchingChar S y = (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) * monomialEval S y := by rfl

/-- Normalized inner product `⟨f, g⟩ = 𝔼_{y ∈ Ω^{U, m}} [f(y) g(y)]`. -/
noncomputable def innerProd {m : ℕ} (f g : LabeledMatching U m → ℝ) : ℝ :=
  𝔼 y : LabeledMatching U m, f y * g y

/-- Formula for `innerProd`. -/
theorem innerProd_eq {m : ℕ} (f g : LabeledMatching U m → ℝ) :
    innerProd f g = 𝔼 y : LabeledMatching U m, f y * g y := by rfl

private def flipLabel : EdgeLabel → EdgeLabel
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

private theorem flipLabel_flipLabel (l : EdgeLabel) : flipLabel (flipLabel l) = l := by
  cases l <;> rfl

private theorem flipLabel_ne_zero_iff (l : EdgeLabel) : flipLabel l ≠ .zero ↔ l ≠ .zero := by
  cases l <;> decide

private theorem toReal_flipLabel (l : EdgeLabel) : (flipLabel l).toReal = -l.toReal := by
  cases l <;> norm_num [flipLabel]

/-- Involution on `Ω^{U, m}` negating the sign on a single edge `e₀` (leaving `0` fixed). -/
private def flipEdgeSign {m : ℕ} (e₀ : Edge U) (y : LabeledMatching U m) : LabeledMatching U m where
  toFun e := if e = e₀ then flipLabel (y.toFun e) else y.toFun e
  isMatching_supp := by
    have hsupp : supp (fun e => if e = e₀ then flipLabel (y.toFun e) else y.toFun e) =
        supp y.toFun := by
      ext e
      simp only [mem_supp]
      split_ifs
      · exact flipLabel_ne_zero_iff _
      · rfl
    rw [hsupp]
    exact y.isMatching_supp
  card_supp := by
    have hsupp : supp (fun e => if e = e₀ then flipLabel (y.toFun e) else y.toFun e) =
        supp y.toFun := by
      ext e
      simp only [mem_supp]
      split_ifs
      · exact flipLabel_ne_zero_iff _
      · rfl
    rw [hsupp]
    exact y.card_supp

private theorem flipEdgeSign_involutive {m : ℕ} (e₀ : Edge U) :
    Function.Involutive (flipEdgeSign (m := m) e₀) := by
  intro y
  ext e
  simp only [flipEdgeSign]
  split_ifs
  · exact flipLabel_flipLabel _
  · rfl

private theorem monomialEval_flipEdgeSign {m : ℕ} (e₀ : Edge U) (S : Finset (Edge U))
    (y : LabeledMatching U m) :
    monomialEval S (flipEdgeSign e₀ y) =
      (if e₀ ∈ S then -1 else 1) * monomialEval S y := by
  simp only [monomialEval, flipEdgeSign]
  by_cases h : e₀ ∈ S
  · simp only [h, ↓reduceIte]
    rw [← mul_prod_erase S _ h, ← mul_prod_erase S (fun e => (y.toFun e).toReal) h]
    simp only [↓reduceIte, toReal_flipLabel]
    have hrest : ∏ x ∈ S.erase e₀, (if x = e₀ then flipLabel (y.toFun x) else y.toFun x).toReal =
        ∏ x ∈ S.erase e₀, (y.toFun x).toReal := by
      refine prod_congr rfl fun x hx => ?_
      simp only [ne_of_mem_erase hx, ↓reduceIte]
    rw [hrest]
    ring
  · simp only [h, ↓reduceIte, one_mul]
    refine prod_congr rfl fun x hx => ?_
    have hne : x ≠ e₀ := fun heq => h (heq ▸ hx)
    simp only [hne, ↓reduceIte]

/-- Expectation of `y^S * y^T` over `Ω^{U, m}` equals `Ψ(|U|, m, |S|)` if `S = T` and `0`
otherwise. -/
theorem expect_monomialEval_mul {m : ℕ} {S T : Finset (Edge U)}
    (hS : S ∈ matchingsLe U m) (hmn : 2 * m ≤ Fintype.card U) :
    𝔼 y : LabeledMatching U m, monomialEval S y * monomialEval T y =
      if S = T then psi (Fintype.card U) m S.card else 0 := by
  have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hsq (y : LabeledMatching U m) :
        monomialEval S y * monomialEval S y = if S ⊆ supp y.toFun then (1 : ℝ) else 0 := by
      simp only [monomialEval, ← prod_mul_distrib]
      by_cases hsub : S ⊆ supp y.toFun
      · simp only [hsub, ↓reduceIte]
        refine prod_eq_one fun e he => ?_
        have hne : y.toFun e ≠ .zero := mem_supp.mp (hsub he)
        cases hy : y.toFun e
        · norm_num
        · exact absurd hy hne
        · norm_num
      · simp only [hsub, ↓reduceIte]
        rw [Finset.not_subset] at hsub
        obtain ⟨e, heS, hen⟩ := hsub
        have hz : y.toFun e = .zero := by
          by_contra hne
          exact hen (mem_supp.mpr hne)
        exact prod_eq_zero heS (by simp [hz])
    simp_rw [hsq]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole,
      card_filter_supset_labeledMatching_div
        (mem_matchingsLe.mp hS).1 (mem_matchingsLe.mp hS).2 hmn]
  · simp only [hST, ↓reduceIte]
    have hne : ∃ e₀, (e₀ ∈ S ∧ e₀ ∉ T) ∨ (e₀ ∉ S ∧ e₀ ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext e
      have := hall e
      tauto
    obtain ⟨e₀, he₀⟩ := hne
    let eFlip : LabeledMatching U m ≃ LabeledMatching U m :=
      (flipEdgeSign_involutive e₀).toPerm (flipEdgeSign e₀)
    have hneg : ∀ y : LabeledMatching U m,
        monomialEval S (eFlip y) * monomialEval T (eFlip y) =
          -(monomialEval S y * monomialEval T y) := by
      intro y
      change monomialEval S (flipEdgeSign e₀ y) * monomialEval T (flipEdgeSign e₀ y) = _
      rw [monomialEval_flipEdgeSign, monomialEval_flipEdgeSign]
      rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hsum : 𝔼 y : LabeledMatching U m, monomialEval S y * monomialEval T y =
        𝔼 y : LabeledMatching U m, -(monomialEval S y * monomialEval T y) := by
      calc 𝔼 y : LabeledMatching U m, monomialEval S y * monomialEval T y
          = 𝔼 y : LabeledMatching U m, monomialEval S (eFlip y) * monomialEval T (eFlip y) := by
              symm
              exact Fintype.expect_equiv eFlip _ _ (fun _ => rfl)
        _ = 𝔼 y : LabeledMatching U m, -(monomialEval S y * monomialEval T y) :=
              expect_congr rfl fun y _ => hneg y
    rw [expect_neg_distrib] at hsum
    linarith

/-- **Proposition 4.3** (`global_hypercontractivity.tex:33-44`, `prop:ortho_set`):
the characters `{χ_S : S ∈ ℳ_{U, ≤ m}}` form an orthonormal set in `L²(Ω^{U, m})`. -/
theorem prop_ortho_set {m : ℕ} {S T : Finset (Edge U)}
    (hS : S ∈ matchingsLe U m) (hmn : 2 * m ≤ Fintype.card U) :
    innerProd (matchingChar (m := m) S) (matchingChar (m := m) T) =
      if S = T then 1 else 0 := by
  simp only [innerProd, matchingChar]
  have hfact : (𝔼 y : LabeledMatching U m,
      ((psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) * monomialEval S y) *
        ((psi (Fintype.card U) m T.card) ^ (-(1 / 2 : ℝ)) * monomialEval T y)) =
      (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) *
        (psi (Fintype.card U) m T.card) ^ (-(1 / 2 : ℝ)) *
        (𝔼 y : LabeledMatching U m, monomialEval S y * monomialEval T y) := by
    rw [Finset.mul_expect]
    refine expect_congr rfl fun y _ => by ring
  rw [hfact, expect_monomialEval_mul hS hmn]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hpos : 0 < psi (Fintype.card U) m S.card :=
      psi_pos (mem_matchingsLe.mp hS).2 hmn
    rw [← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
  · simp [hST]

end CharactersAndInnerProd

/-! ### Discrete Derivatives and Derivative-Based Globalness -/

section SignProdHelpers

variable {U : Type*}

/-- Sign product `z^S = ∏_{e ∈ S} (-1)^{z_e}` for `z : S → Bool`. -/
def signProd (S : Finset (Edge U)) (z : S → Bool) : ℝ :=
  ∏ e : S, (EdgeLabel.ofBool (z e)).toReal

/-- Formula for `signProd`. -/
theorem signProd_apply (S : Finset (Edge U)) (z : S → Bool) :
    signProd S z = ∏ e : S, (EdgeLabel.ofBool (z e)).toReal := by rfl

theorem signProd_eq_neg_one_pow (S : Finset (Edge U)) (z : S → Bool) :
    signProd S z = ∏ e : S, (-1 : ℝ) ^ (z e).toNat :=
  prod_congr rfl fun e _ => EdgeLabel.toReal_ofBool (z e)

theorem abs_signProd (S : Finset (Edge U)) (z : S → Bool) : |signProd S z| = 1 := by
  rw [signProd, Finset.abs_prod]
  refine prod_eq_one fun e _ => ?_
  cases z e <;> norm_num

/-- Average of `∏_{e ∈ A} (-1)^{z_e}` over `z : S → Bool` is `1` if `A = ∅` and `0` otherwise. -/
theorem expect_prod_sign_eq_ite [DecidableEq U] {S : Finset (Edge U)} (A : Finset S) :
    𝔼 z : S → Bool, (∏ e ∈ A, (EdgeLabel.ofBool (z e)).toReal) =
      if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp
  · simp only [hA, ↓reduceIte]
    obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    let flip : (S → Bool) ≃ (S → Bool) :=
      { toFun := fun z => Function.update z e₀ (!z e₀)
        invFun := fun z => Function.update z e₀ (!z e₀)
        left_inv := fun z => by
          funext e
          by_cases h : e = e₀
          · subst h; simp
          · simp [Function.update_of_ne h]
        right_inv := fun z => by
          funext e
          by_cases h : e = e₀
          · subst h; simp
          · simp [Function.update_of_ne h] }
    have hneg (z : S → Bool) :
        ∏ e ∈ A, (EdgeLabel.ofBool (flip z e)).toReal =
          -(∏ e ∈ A, (EdgeLabel.ofBool (z e)).toReal) := by
      rw [← mul_prod_erase A _ he₀,
        ← mul_prod_erase A (fun e => (EdgeLabel.ofBool (z e)).toReal) he₀]
      have h0 : (EdgeLabel.ofBool (flip z e₀)).toReal = -(EdgeLabel.ofBool (z e₀)).toReal := by
        simp only [flip, Equiv.coe_fn_mk, Function.update_self]
        cases z e₀ <;> norm_num
      have hrest : ∏ e ∈ A.erase e₀, (EdgeLabel.ofBool (flip z e)).toReal =
          ∏ e ∈ A.erase e₀, (EdgeLabel.ofBool (z e)).toReal := by
        refine prod_congr rfl fun e he => ?_
        simp only [flip, Equiv.coe_fn_mk, Function.update_of_ne (ne_of_mem_erase he)]
      rw [h0, hrest]
      ring
    have hsum : 𝔼 z : S → Bool, (∏ e ∈ A, (EdgeLabel.ofBool (z e)).toReal) =
        𝔼 z : S → Bool, -(∏ e ∈ A, (EdgeLabel.ofBool (z e)).toReal) := by
      calc 𝔼 z : S → Bool, (∏ e ∈ A, (EdgeLabel.ofBool (z e)).toReal)
          = 𝔼 z : S → Bool, (∏ e ∈ A, (EdgeLabel.ofBool (flip z e)).toReal) := by
              symm
              exact Fintype.expect_equiv flip _ _ (fun _ => rfl)
        _ = 𝔼 z : S → Bool, -(∏ e ∈ A, (EdgeLabel.ofBool (z e)).toReal) :=
              expect_congr rfl fun z _ => hneg z
    rw [expect_neg_distrib] at hsum
    linarith

end SignProdHelpers

section DiscreteDerivatives

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Discrete derivative `D_S[f] : Ω^{U, m}_{\setminus S} → ℝ`
(`global_hypercontractivity.tex:69-75`, `def:derivative`). -/
noncomputable def discreteDeriv {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (f : LabeledMatching U m → ℝ) : RestrictedMatching U m S → ℝ :=
  fun y => 𝔼 z : S → Bool, signProd S z * f (embedMatching hS hSm y z)

/-- Formula for `discreteDeriv`. -/
theorem discreteDeriv_apply {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (f : LabeledMatching U m → ℝ) (y : RestrictedMatching U m S) :
    discreteDeriv hS hSm f y = 𝔼 z : S → Bool, signProd S z * f (embedMatching hS hSm y z) := by
  rfl

/-- Linearity of `D_S` with respect to addition. -/
theorem discreteDeriv_add {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (f g : LabeledMatching U m → ℝ) (y : RestrictedMatching U m S) :
    discreteDeriv hS hSm (fun x => f x + g x) y =
      discreteDeriv hS hSm f y + discreteDeriv hS hSm g y := by
  simp only [discreteDeriv, mul_add, expect_add_distrib]

/-- Linearity of `D_S` with respect to scalar multiplication. -/
theorem discreteDeriv_const_mul {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (c : ℝ) (f : LabeledMatching U m → ℝ) (y : RestrictedMatching U m S) :
    discreteDeriv hS hSm (fun x => c * f x) y = c * discreteDeriv hS hSm f y := by
  simp only [discreteDeriv, Finset.mul_expect]
  refine expect_congr rfl fun z _ => by ring

/-- Linearity of `D_S` over finite sums. -/
theorem discreteDeriv_sum {ι : Type*} {m : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (s : Finset ι) (F : ι → LabeledMatching U m → ℝ)
    (y : RestrictedMatching U m S) :
    discreteDeriv hS hSm (fun x => ∑ i ∈ s, F i x) y =
      ∑ i ∈ s, discreteDeriv hS hSm (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteDeriv]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [discreteDeriv_add, ih]

/-- An edge lifted from `U \ N(T)` cannot belong to `T`. -/
theorem liftEdge_not_mem_of_compl {T : Finset (Edge U)}
    (e' : Edge {u : U // u ∉ incidentVertices T}) : liftEdge e' ∉ T := by
  intro hmem
  rcases e' with ⟨x', hx'⟩
  induction x' using Sym2.ind with
  | _ a b =>
    have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 := by rw [liftEdge_mk]; simp
    exact a.2 (mem_incidentVertices.mpr ⟨_, hmem, ha⟩)

/-- Equivalence identifying `{u : {u // u ∉ N(T)} // u.1 ∉ N(S')}` with
`{u : U // u ∉ N(S ∪ T)}` when `S` and `T` are vertex-disjoint matchings and `S'` is the pull-back
of `S` to `U \ N(T)`. -/
def nestedComplementEquiv {S T : Finset (Edge U)}
    (S' : Finset (Edge {u : U // u ∉ incidentVertices T}))
    (hS' : S'.map (liftEdgeEmb fun u => u ∉ incidentVertices T) = S) :
    {v : {u : U // u ∉ incidentVertices T} // v ∉ incidentVertices S'} ≃
      {u : U // u ∉ incidentVertices (S ∪ T)} where
  toFun v := ⟨v.1.1, by
    intro hinc
    obtain ⟨e, he, huv⟩ := mem_incidentVertices.mp hinc
    rcases mem_union.mp he with heS | heT
    · rw [← hS'] at heS
      rcases mem_map.mp heS with ⟨e', he', rfl⟩
      rw [liftEdgeEmb_apply] at huv
      obtain ⟨_, hv'⟩ := (mem_liftEdge_iff e' v.1.1).mp huv
      exact v.2 (mem_incidentVertices.mpr ⟨e', he', hv'⟩)
    · exact v.1.2 (mem_incidentVertices.mpr ⟨e, heT, huv⟩)⟩
  invFun u := ⟨⟨u.1, fun h => u.2 (by
      obtain ⟨e, heT, hue⟩ := mem_incidentVertices.mp h
      exact mem_incidentVertices.mpr ⟨e, mem_union_right S heT, hue⟩)⟩, fun h => u.2 (by
      obtain ⟨e', he', hue'⟩ := mem_incidentVertices.mp h
      refine mem_incidentVertices.mpr ⟨liftEdge e', mem_union_left T ?_, ?_⟩
      · rw [← hS']; exact mem_map.mpr ⟨e', he', liftEdgeEmb_apply e'⟩
      · exact (mem_liftEdge_iff e' u.1).mpr ⟨_, hue'⟩)⟩
  left_inv v := by rfl
  right_inv u := by rfl

/-- Transport a labeled matching along an equivalence of vertex types and equal matching sizes. -/
def transportLabeledMatching {V : Type*} [Fintype V] [DecidableEq V] {m₁ m₂ : ℕ}
    (e : U ≃ V) (hm : m₁ = m₂) (y : LabeledMatching U m₁) : LabeledMatching V m₂ where
  toFun f := y.toFun ((edgeEquiv e).symm f)
  isMatching_supp := by
    intro f₁ h₁ f₂ h₂ hne v hv₁ hv₂
    have h1' : (edgeEquiv e).symm f₁ ∈ supp y.toFun :=
      (mem_supp (U := U)).mpr ((mem_supp (U := V)).mp h₁)
    have h2' : (edgeEquiv e).symm f₂ ∈ supp y.toFun :=
      (mem_supp (U := U)).mpr ((mem_supp (U := V)).mp h₂)
    have hne' : (edgeEquiv e).symm f₁ ≠ (edgeEquiv e).symm f₂ :=
      fun h => hne ((edgeEquiv e).symm.injective h)
    have hv1' : e.symm v ∈ ((edgeEquiv e).symm f₁).1 := by
      rw [edgeEquiv_symm_eq, mem_edgeEquiv_iff]; simpa using hv₁
    have hv2' : e.symm v ∈ ((edgeEquiv e).symm f₂).1 := by
      rw [edgeEquiv_symm_eq, mem_edgeEquiv_iff]; simpa using hv₂
    exact y.isMatching_supp _ h1' _ h2' hne' (e.symm v) hv1' hv2'
  card_supp := by
    subst hm
    have hmap : supp (fun f => y.toFun ((edgeEquiv e).symm f)) =
        (supp y.toFun).map (edgeEquiv e).toEmbedding := by
      ext f
      simp only [mem_supp, mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hf
        exact ⟨(edgeEquiv e).symm f, hf, (edgeEquiv e).apply_symm_apply f⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [Equiv.symm_apply_apply] using hx
    rw [hmap, card_map, y.card_supp]

/-- Equivalence of `LabeledMatching` induced by vertex equivalence and size equality. -/
def labeledMatchingCongr {V : Type*} [Fintype V] [DecidableEq V] {m₁ m₂ : ℕ}
    (e : U ≃ V) (hm : m₁ = m₂) : LabeledMatching U m₁ ≃ LabeledMatching V m₂ where
  toFun := transportLabeledMatching e hm
  invFun := transportLabeledMatching e.symm hm.symm
  left_inv y := by
    subst hm
    ext f
    simp only [transportLabeledMatching, Equiv.symm_symm,
      ← edgeEquiv_symm_eq, Equiv.symm_apply_apply]
  right_inv y := by
    subst hm
    ext f
    simp only [transportLabeledMatching, Equiv.symm_symm,
      ← edgeEquiv_symm_eq, Equiv.apply_symm_apply]

/-- **Lemma 4.6** (`global_hypercontractivity.tex:79-95`, `lem:derivatives-compose`):
for vertex-disjoint matchings `S` and `T` with `|S ∪ T| ≤ m`, iterated differentiation
`D_{S'}[D_T[f]]` coincides with `D_{S ∪ T}[f]` under the canonical identification of residual
domains. -/
theorem derivatives_compose {m : ℕ} {S T : Finset (Edge U)}
    (S' : Finset (Edge {u : U // u ∉ incidentVertices T}))
    (hS' : S'.map (liftEdgeEmb fun u => u ∉ incidentVertices T) = S)
    (hT : IsMatching T) (hS'm : IsMatching S') (hST : IsMatching (S ∪ T))
    (hcard : (S ∪ T).card ≤ m) (f : LabeledMatching U m → ℝ)
    (y : RestrictedMatching {u : U // u ∉ incidentVertices T} (m - T.card) S') :
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro e heS heT
      rw [← hS'] at heS
      rcases mem_map.mp heS with ⟨e', _, rfl⟩
      rw [liftEdgeEmb_apply] at heT
      exact liftEdge_not_mem_of_compl e' heT
    have hTm : T.card ≤ m := (card_le_card subset_union_right).trans hcard
    have hS'le : S'.card ≤ m - T.card := by
      have h1 : S'.card = S.card := by rw [← hS', card_map]
      have h2 : S.card + T.card = (S ∪ T).card := (card_union_of_disjoint hdisj).symm
      omega
    have hsz : (m - T.card) - S'.card = m - (S ∪ T).card := by
      have h1 : S'.card = S.card := by rw [← hS', card_map]
      have h2 : S.card + T.card = (S ∪ T).card := (card_union_of_disjoint hdisj).symm
      omega
    discreteDeriv hS'm hS'le (discreteDeriv hT hTm f) y =
      discreteDeriv hST hcard f
        (transportLabeledMatching (nestedComplementEquiv S' hS') hsz y) := by
  intro hdisj hTm hS'le hsz
  -- Equivalence `(S' → Bool) × (T → Bool) ≃ ((S ∪ T) → Bool)`
  let eST : (S' → Bool) × (T → Bool) ≃ (↥(S ∪ T) → Bool) :=
    { toFun := fun p e =>
        if h1 : e.1 ∈ T then p.2 ⟨e.1, h1⟩
        else
          have hSmem : e.1 ∈ S := by
            rcases mem_union.mp e.2 with hS | hT'
            · exact hS
            · exact absurd hT' h1
          have hSmem' : e.1 ∈ S'.map (liftEdgeEmb fun u => u ∉ incidentVertices T) :=
            hS'.symm ▸ hSmem
          have hP : ∀ u ∈ e.1.1, u ∉ incidentVertices T := by
            rcases mem_map.mp hSmem' with ⟨e', _, heq⟩
            rw [liftEdgeEmb_apply] at heq
            intro u hu
            rw [← heq] at hu
            exact ((mem_liftEdge_iff e' u).mp hu).1
          have hu : unliftEdge e.1 hP ∈ S' := by
            rcases mem_map.mp hSmem' with ⟨e', he', heq⟩
            rw [liftEdgeEmb_apply] at heq
            have : unliftEdge e.1 hP = e' :=
              liftEdge_injective (by rw [liftEdge_unliftEdge, heq])
            rwa [this]
          p.1 ⟨unliftEdge e.1 hP, hu⟩
      invFun := fun z =>
        (fun e' => z ⟨liftEdge e'.1, mem_union_left T (by
            rw [← hS']; exact mem_map.mpr ⟨e'.1, e'.2, liftEdgeEmb_apply e'.1⟩)⟩,
         fun e => z ⟨e.1, mem_union_right S e.2⟩)
      left_inv := fun ⟨z₁, z₂⟩ => by
        apply Prod.ext
        · funext e'
          have hnotT : liftEdge e'.1 ∉ T := liftEdge_not_mem_of_compl e'.1
          simp only [dite_eq_right hnotT]
          congr 1
          apply Subtype.ext
          exact liftEdge_injective (liftEdge_unliftEdge (liftEdge e'.1) _)
        · funext e
          simp only [dite_eq_left e.2]
      right_inv := fun z => by
        funext e
        by_cases h1 : e.1 ∈ T
        · simp only [dite_eq_left h1]
        · simp only [dite_eq_right h1]
          congr 1
          apply Subtype.ext
          exact liftEdge_unliftEdge e.1 _ }
  -- Check that `signProd` and `embedMatching` agree under `eST`
  have hsign (z₁ : S' → Bool) (z₂ : T → Bool) :
      signProd S' z₁ * signProd T z₂ = signProd (S ∪ T) (eST (z₁, z₂)) := by
    simp only [signProd]
    have hS'_eq : ∏ e' : S', (EdgeLabel.ofBool (z₁ e')).toReal =
        ∏ e ∈ S.attach, (EdgeLabel.ofBool (eST (z₁, z₂) ⟨e.1, mem_union_left T e.2⟩)).toReal := by
      refine Finset.prod_bij (fun e' _ => ⟨liftEdge e'.1, by
          rw [← hS']; exact mem_map.mpr ⟨e'.1, e'.2, liftEdgeEmb_apply e'.1⟩⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_attach _ _
      · intro a _ b _ h
        exact Subtype.ext (liftEdge_injective (congrArg Subtype.val h))
      · intro ⟨e, he⟩ _
        have he' := he
        rw [← hS'] at he'
        rcases mem_map.mp he' with ⟨e', he'S', rfl⟩
        exact ⟨⟨e', he'S'⟩, mem_univ _, Subtype.ext (liftEdgeEmb_apply e').symm⟩
      · intro e' _
        have hnotT : liftEdge e'.1 ∉ T := liftEdge_not_mem_of_compl e'.1
        simp only [eST, Equiv.coe_fn_mk, dite_eq_right hnotT]
        congr 3
        apply Subtype.ext
        exact (liftEdge_injective (liftEdge_unliftEdge (liftEdge e'.1) _)).symm
    have hT_eq : ∏ e : T, (EdgeLabel.ofBool (z₂ e)).toReal =
        ∏ e ∈ T.attach, (EdgeLabel.ofBool (eST (z₁, z₂) ⟨e.1, mem_union_right S e.2⟩)).toReal := by
      refine prod_congr rfl fun e _ => ?_
      simp [eST, e.2]
    rw [hS'_eq, hT_eq]
    let F : Edge U → ℝ := fun e =>
      if h : e ∈ S ∪ T then (EdgeLabel.ofBool (eST (z₁, z₂) ⟨e, h⟩)).toReal else 1
    have h1 : ∏ e ∈ S.attach, (EdgeLabel.ofBool (eST (z₁, z₂) ⟨e.1, mem_union_left T e.2⟩)).toReal =
        ∏ e ∈ S, F e := by
      rw [← Finset.prod_attach S F]
      refine prod_congr rfl fun e _ => ?_
      simp only [F, dite_eq_left (mem_union_left T e.2)]
    have h2 :
        ∏ e ∈ T.attach, (EdgeLabel.ofBool (eST (z₁, z₂) ⟨e.1, mem_union_right S e.2⟩)).toReal =
          ∏ e ∈ T, F e := by
      rw [← Finset.prod_attach T F]
      refine prod_congr rfl fun e _ => ?_
      simp only [F, dite_eq_left (mem_union_right S e.2)]
    have h3 : ∏ e : ↥(S ∪ T), (EdgeLabel.ofBool (eST (z₁, z₂) e)).toReal = ∏ e ∈ S ∪ T, F e := by
      rw [← Finset.prod_attach (S ∪ T) F]
      refine prod_congr rfl fun e _ => ?_
      simp only [F, dite_eq_left e.2]
    rw [h1, h2, h3, prod_union hdisj]
  have hembed (z₁ : S' → Bool) (z₂ : T → Bool) :
      embedMatching hT hTm (embedMatching hS'm hS'le y z₁) z₂ =
        embedMatching hST hcard (transportLabeledMatching (nestedComplementEquiv S' hS') hsz y)
          (eST (z₁, z₂)) := by
    ext e
    by_cases heT : e ∈ T
    · rw [embedMatching_apply_mem hT hTm _ z₂ heT,
        embedMatching_apply_mem hST hcard _ _ (mem_union_right S heT)]
      simp [eST, heT]
    · by_cases heS : e ∈ S
      · have heS' := heS
        rw [← hS'] at heS'
        rcases mem_map.mp heS' with ⟨e', he'S', rfl⟩
        rw [liftEdgeEmb_apply, embedMatching_apply_lift hT hTm _ z₂ e',
          embedMatching_apply_mem hS'm hS'le y z₁ he'S',
          embedMatching_apply_mem hST hcard _ _ (mem_union_left T (by rwa [← liftEdgeEmb_apply]))]
        have heT' : liftEdge e' ∉ T := by rwa [← liftEdgeEmb_apply]
        simp only [eST, Equiv.coe_fn_mk, dite_eq_right heT']
        congr 2
        apply Subtype.ext
        exact (liftEdge_injective (liftEdge_unliftEdge (liftEdge e') _)).symm
      · have henotST : e ∉ S ∪ T := by
          intro h; rcases mem_union.mp h with h1 | h2
          · exact heS h1
          · exact heT h2
        by_cases hP : ∀ u ∈ e.1, u ∉ incidentVertices (S ∪ T)
        · have hPT : ∀ u ∈ e.1, u ∉ incidentVertices T := fun u hu hinc =>
            hP u hu (by
              obtain ⟨f, hfT, huf⟩ := mem_incidentVertices.mp hinc
              exact mem_incidentVertices.mpr ⟨f, mem_union_right S hfT, huf⟩)
          let e₁ := unliftEdge e hPT
          have he₁_lift : liftEdge e₁ = e := liftEdge_unliftEdge e hPT
          have he₁_notS' : e₁ ∉ S' := by
            intro hmem
            apply heS
            rw [← hS']
            exact mem_map.mpr ⟨e₁, hmem, by rw [liftEdgeEmb_apply, he₁_lift]⟩
          have hPS' : ∀ v ∈ e₁.1, v ∉ incidentVertices S' := by
            intro v hv hinc
            obtain ⟨f', hf', hvf'⟩ := mem_incidentVertices.mp hinc
            apply hP v.1
            · rw [← he₁_lift]
              exact (mem_liftEdge_iff e₁ v.1).mpr ⟨v.2, hv⟩
            · refine mem_incidentVertices.mpr ⟨liftEdge f', mem_union_left T ?_, ?_⟩
              · rw [← hS']; exact mem_map.mpr ⟨f', hf', liftEdgeEmb_apply f'⟩
              · exact (mem_liftEdge_iff f' v.1).mpr ⟨v.2, hvf'⟩
          let e₂ := unliftEdge e₁ hPS'
          have he₂_lift : liftEdge e₂ = e₁ := liftEdge_unliftEdge e₁ hPS'
          conv_lhs => rw [← he₁_lift]
          rw [embedMatching_apply_lift hT hTm]
          conv_lhs => rw [← he₂_lift]
          rw [embedMatching_apply_lift hS'm hS'le]
          let e₃ := unliftEdge e hP
          have he₃_lift : liftEdge e₃ = e := liftEdge_unliftEdge e hP
          conv_rhs => rw [← he₃_lift]
          rw [embedMatching_apply_lift hST hcard]
          simp only [transportLabeledMatching]
          congr 1
          apply liftEdge_injective
          apply liftEdge_injective
          rw [he₂_lift, he₁_lift, ← he₃_lift]
          apply Subtype.ext
          ext u
          rw [mem_liftEdge_iff, mem_liftEdge_iff]
          constructor
          · rintro ⟨huST, hu3⟩
            have huT : u ∉ incidentVertices T :=
              ((nestedComplementEquiv S' hS').symm ⟨u, huST⟩).1.2
            have huS' : ⟨u, huT⟩ ∉ incidentVertices S' :=
              ((nestedComplementEquiv S' hS').symm ⟨u, huST⟩).2
            refine ⟨huT, (mem_liftEdge_iff _ _).mpr ⟨huS', ?_⟩⟩
            rw [edgeEquiv_symm_eq, mem_edgeEquiv_iff]
            exact hu3
          · rintro ⟨huT, h2⟩
            obtain ⟨huS', h3⟩ := (mem_liftEdge_iff _ _).mp h2
            rw [edgeEquiv_symm_eq, mem_edgeEquiv_iff] at h3
            have huST : u ∉ incidentVertices (S ∪ T) :=
              (nestedComplementEquiv S' hS' ⟨⟨u, huT⟩, huS'⟩).2
            exact ⟨huST, h3⟩
        · rw [embedMatching_apply_other hST hcard _ _ henotST hP]
          by_cases hPT : ∀ u ∈ e.1, u ∉ incidentVertices T
          · let e₁ := unliftEdge e hPT
            have he₁_lift : liftEdge e₁ = e := liftEdge_unliftEdge e hPT
            have he₁_notS' : e₁ ∉ S' := by
              intro hmem
              apply heS
              rw [← hS']
              exact mem_map.mpr ⟨e₁, hmem, by rw [liftEdgeEmb_apply, he₁_lift]⟩
            have hnotPS' : ¬∀ v ∈ e₁.1, v ∉ incidentVertices S' := by
              intro hall
              apply hP
              intro u hu hinc
              obtain ⟨f, hfST, huf⟩ := mem_incidentVertices.mp hinc
              rcases mem_union.mp hfST with hfS | hfT
              · rw [← hS'] at hfS
                rcases mem_map.mp hfS with ⟨f', hf'S', rfl⟩
                rw [liftEdgeEmb_apply] at huf
                obtain ⟨huT, huf'⟩ := (mem_liftEdge_iff f' u).mp huf
                have hu₁ : ⟨u, huT⟩ ∈ e₁.1 := by
                  rw [← he₁_lift] at hu
                  obtain ⟨_, hu'⟩ := (mem_liftEdge_iff e₁ u).mp hu
                  exact hu'
                exact hall ⟨u, huT⟩ hu₁ (mem_incidentVertices.mpr ⟨f', hf'S', huf'⟩)
              · exact hPT u hu (mem_incidentVertices.mpr ⟨f, hfT, huf⟩)
            conv_lhs => rw [← he₁_lift]
            rw [embedMatching_apply_lift hT hTm]
            exact embedMatching_apply_other hS'm hS'le y z₁ he₁_notS' hnotPS'
          · exact embedMatching_apply_other hT hTm _ z₂ heT hPT
  -- Now evaluate the iterated expectation via `Fintype.expect_prod_type` and `eST`
  simp only [discreteDeriv]
  calc 𝔼 z₁ : S' → Bool, signProd S' z₁ *
          𝔼 z₂ : T → Bool,
            signProd T z₂ * f (embedMatching hT hTm (embedMatching hS'm hS'le y z₁) z₂)
      = 𝔼 z₁ : S' → Bool, 𝔼 z₂ : T → Bool,
          (signProd S' z₁ * signProd T z₂) *
            f (embedMatching hT hTm (embedMatching hS'm hS'le y z₁) z₂) := by
        refine expect_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_expect]
        refine expect_congr rfl fun z₂ _ => by ring
    _ = 𝔼 p : (S' → Bool) × (T → Bool),
          signProd (S ∪ T) (eST p) *
            f (embedMatching hST hcard
              (transportLabeledMatching (nestedComplementEquiv S' hS') hsz y) (eST p)) := by
        rw [Fintype.expect_prod_type (f := fun p : (S' → Bool) × (T → Bool) =>
          signProd (S ∪ T) (eST p) *
            f (embedMatching hST hcard
              (transportLabeledMatching (nestedComplementEquiv S' hS') hsz y) (eST p)))]
        refine expect_congr rfl fun z₁ _ => expect_congr rfl fun z₂ _ => ?_
        rw [hsign z₁ z₂, hembed z₁ z₂]
    _ = 𝔼 z : ↥(S ∪ T) → Bool,
          signProd (S ∪ T) z *
            f (embedMatching hST hcard
              (transportLabeledMatching (nestedComplementEquiv S' hS') hsz y) z) :=
        Fintype.expect_equiv eST _ _ (fun _ => rfl)

/-- Derivative-based `(r, λ, d)`-`L^p`-globalness (`global_hypercontractivity.tex:99-101`,
`def:derivative-based-global`). -/
def IsDerivGlobal {m : ℕ} (r lam : ℝ) (d : ℕ) (p : ℝ) (f : LabeledMatching U m → ℝ) : Prop :=
  ∀ (S : Finset (Edge U)) (hS : IsMatching S), S.card ≤ d → ∀ (hSm : S.card ≤ m),
    Cslib.lpNorm p (discreteDeriv hS hSm f) ≤ r ^ S.card * lam

/-- Unfolding characterization of `IsDerivGlobal`. -/
theorem isDerivGlobal_iff {m : ℕ} {r lam : ℝ} {d : ℕ} {p : ℝ} {f : LabeledMatching U m → ℝ} :
    IsDerivGlobal r lam d p f ↔
      ∀ (S : Finset (Edge U)) (hS : IsMatching S), S.card ≤ d → ∀ (hSm : S.card ≤ m),
        Cslib.lpNorm p (discreteDeriv hS hSm f) ≤ r ^ S.card * lam :=
  Iff.rfl

/-- **Corollary 4.8** (`global_hypercontractivity.tex:105-111`, `cor:globalness-of-derivative`):
if `f` is `(r, λ, d)`-`L^p`-global, then `D_T[f]` is `(r, r^{|T|} λ, d - |T|)`-`L^p`-global. -/
theorem globalness_of_derivative {m d : ℕ} {r lam p : ℝ} {f : LabeledMatching U m → ℝ}
    (hf : IsDerivGlobal r lam d p f) {T : Finset (Edge U)} (hT : IsMatching T)
    (hTd : T.card ≤ d) (hTm : T.card ≤ m) :
    IsDerivGlobal r (r ^ T.card * lam) (d - T.card) p (discreteDeriv hT hTm f) := by
  intro S' hS' hS'd hS'm
  let S := S'.map (liftEdgeEmb fun u => u ∉ incidentVertices T)
  have hS_card : S.card = S'.card := card_map _
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro e heS heT
    rcases mem_map.mp heS with ⟨e', _, rfl⟩
    rw [liftEdgeEmb_apply] at heT
    exact liftEdge_not_mem_of_compl e' heT
  have hST : IsMatching (S ∪ T) := by
    intro e₁ h₁ e₂ h₂ hne u hu₁ hu₂
    rcases mem_union.mp h₁ with h₁S | h₁T <;> rcases mem_union.mp h₂ with h₂S | h₂T
    · rcases mem_map.mp h₁S with ⟨e₁', he₁', rfl⟩
      rcases mem_map.mp h₂S with ⟨e₂', he₂', rfl⟩
      rw [liftEdgeEmb_apply] at hu₁ hu₂
      obtain ⟨hu, hu₁'⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
      obtain ⟨_, hu₂'⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
      exact hS' e₁' he₁' e₂' he₂' (fun h => hne (by subst h; rfl)) ⟨u, hu⟩ hu₁' hu₂'
    · rcases mem_map.mp h₁S with ⟨e₁', _, rfl⟩
      rw [liftEdgeEmb_apply] at hu₁
      exact ((mem_liftEdge_iff e₁' u).mp hu₁).1 (mem_incidentVertices.mpr ⟨e₂, h₂T, hu₂⟩)
    · rcases mem_map.mp h₂S with ⟨e₂', _, rfl⟩
      rw [liftEdgeEmb_apply] at hu₂
      exact ((mem_liftEdge_iff e₂' u).mp hu₂).1 (mem_incidentVertices.mpr ⟨e₁, h₁T, hu₁⟩)
    · exact hT e₁ h₁T e₂ h₂T hne u hu₁ hu₂
  have hST_card : (S ∪ T).card = S'.card + T.card := by
    rw [card_union_of_disjoint hdisj, hS_card]
  have hST_d : (S ∪ T).card ≤ d := by omega
  have hST_m : (S ∪ T).card ≤ m := by omega
  have hsz : (m - T.card) - S'.card = m - (S ∪ T).card := by omega
  have hcomp : discreteDeriv hS' hS'm (discreteDeriv hT hTm f) =
      (discreteDeriv hST hST_m f) ∘
        (labeledMatchingCongr (nestedComplementEquiv S' rfl) hsz) := by
    funext y
    exact derivatives_compose S' rfl hT hS' hST hST_m f y
  rw [hcomp, Cslib.lpNorm_equiv]
  calc Cslib.lpNorm p (discreteDeriv hST hST_m f)
      ≤ r ^ (S ∪ T).card * lam := hf (S ∪ T) hST hST_d hST_m
    _ = r ^ S'.card * (r ^ T.card * lam) := by rw [hST_card, pow_add, mul_assoc]

/-- Indicator function `1_A : Ω^{U, m} → ℝ` of a subset `A ⊆ Ω^{U, m}`. -/
def indicatorOf {m : ℕ} (A : Finset (LabeledMatching U m)) : LabeledMatching U m → ℝ :=
  fun y => if y ∈ A then 1 else 0

/-- Formula for `indicatorOf`. -/
theorem indicatorOf_apply {m : ℕ} (A : Finset (LabeledMatching U m)) (y : LabeledMatching U m) :
    indicatorOf A y = if y ∈ A then 1 else 0 := by rfl

/-- **Proposition 4.9** (`global_hypercontractivity.tex:120-131`, `prop:connecting-two-globalness`):
the indicator `φ = 1_A` of a global set `A ⊆ Ω^{U, m}` is `(2^{1/p}, ‖φ‖_p, m)`-`L^p`-global
for every `1 ≤ p`. -/
theorem connecting_two_globalness {m : ℕ} {A : Finset (LabeledMatching U m)}
    (hA : IsGlobal A) (hmn : 2 * m ≤ Fintype.card U) {p : ℝ} (hp : 1 ≤ p) :
    IsDerivGlobal ((2 : ℝ) ^ p⁻¹) (Cslib.lpNorm p (indicatorOf A)) m p (indicatorOf A) := by
  intro S hS hSm _
  have hp0 : p ≠ 0 := by linarith
  have hp_pos : 0 < p := by linarith
  -- Pointwise Jensen for `t ↦ t^p` on `ℝ≥0`
  have hpt (y : RestrictedMatching U m S) :
      |discreteDeriv hS hSm (indicatorOf A) y| ^ p ≤
        𝔼 z : S → Bool, |indicatorOf A (embedMatching hS hSm y z)| ^ p := by
    have h1 : |discreteDeriv hS hSm (indicatorOf A) y| ≤
        𝔼 z : S → Bool, |indicatorOf A (embedMatching hS hSm y z)| := by
      simp only [discreteDeriv]
      calc |𝔼 z : S → Bool, signProd S z * indicatorOf A (embedMatching hS hSm y z)|
          ≤ 𝔼 z : S → Bool,
              |signProd S z * indicatorOf A (embedMatching hS hSm y z)| :=
            Finset.abs_expect_le _ _
        _ = 𝔼 z : S → Bool, |indicatorOf A (embedMatching hS hSm y z)| := by
            refine expect_congr rfl fun z _ => by rw [abs_mul, abs_signProd, one_mul]
    have h2 : (𝔼 z : S → Bool, |indicatorOf A (embedMatching hS hSm y z)|) ^ p ≤
        𝔼 z : S → Bool, |indicatorOf A (embedMatching hS hSm y z)| ^ p := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (S → Bool) : ℝ) := by positivity
      have hw : ∑ _z : S → Bool, ((Fintype.card (S → Bool) : ℝ)⁻¹) = 1 := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      have hjen := Real.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (S → Bool))
        (fun _ => (Fintype.card (S → Bool) : ℝ)⁻¹)
        (fun z => |indicatorOf A (embedMatching hS hSm y z)|)
        (fun _ _ => by positivity) hw (fun _ _ => abs_nonneg _) hp
      simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum] using hjen
    exact (Real.rpow_le_rpow (abs_nonneg _) h1 hp_pos.le).trans h2
  -- Bound `𝔼 y, |φ(i(y, z))|^p ≤ 2^{|S|} * 𝔼 ξ, |φ(ξ)|^p` for each fixed `z : S → Bool`
  have hfiber (z : S → Bool) :
      𝔼 y : RestrictedMatching U m S, |indicatorOf A (embedMatching hS hSm y z)| ^ p ≤
        (2 : ℝ) ^ S.card * 𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p := by
    let zGraph : SignedGraph U := fun e => if h : e ∈ S then EdgeLabel.ofBool (z ⟨e, h⟩) else .zero
    have hsupp_z : supp zGraph = S := by
      ext e
      simp only [mem_supp, zGraph]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hz_rest : IsRestriction m zGraph := by
      rw [isRestriction_iff hmn, hsupp_z]
      exact ⟨hS, hSm⟩
    have hglob := (isGlobalSet_iff.mp (isGlobal_iff.mp hA)).2 zGraph hz_rest
      (subsumes_zeroConstraint zGraph)
    rw [supp_zeroConstraint, card_empty, Nat.sub_zero, restrictedSpace_zeroConstraint,
      inter_univ, hsupp_z] at hglob
    have hind_pow (ξ : LabeledMatching U m) :
        |indicatorOf A ξ| ^ p = if ξ ∈ A then (1 : ℝ) else 0 := by
      by_cases hξ : ξ ∈ A
      · simp [indicatorOf, hξ]
      · simp [indicatorOf, hξ, Real.zero_rpow hp0]
    simp_rw [hind_pow]
    have hcard_emb :
        (univ.filter fun y : RestrictedMatching U m S => embedMatching hS hSm y z ∈ A).card =
          (A ∩ restrictedSpace m zGraph).card := by
      refine Finset.card_bij (fun y _ => embedMatching hS hSm y z) ?_ ?_ ?_
      · intro y hy
        rw [mem_inter, mem_restrictedSpace]
        refine ⟨(mem_filter.mp hy).2, ?_⟩
        intro e he
        have heS : e ∈ S := by rw [← hsupp_z]; exact mem_supp.mpr he
        rw [embedMatching_apply_mem hS hSm y z heS]
        simp [zGraph, heS]
      · intro y₁ _ y₂ _ hEq
        exact (Prod.ext_iff.mp
          (embedMatching_injective hS hSm (a₁ := (y₁, z)) (a₂ := (y₂, z)) hEq)).1
      · intro ξ hξ
        rw [mem_inter, mem_restrictedSpace] at hξ
        have hsub : S ⊆ supp ξ.toFun := by
          rw [← hsupp_z]; exact hξ.2.supp_subset
        obtain ⟨⟨y, z'⟩, hEq⟩ := (embedMatchingEquiv hS hSm).surjective ⟨ξ, hsub⟩
        have hval : embedMatching hS hSm y z' = ξ := by
          have := congrArg Subtype.val hEq
          simpa only [embedMatchingEquiv_apply] using this
        have hz' : z' = z := by
          funext e
          have h1 : (embedMatching hS hSm y z').toFun e.1 = ξ.toFun e.1 :=
            congrFun (congrArg LabeledMatching.toFun hval) e.1
          rw [embedMatching_apply_mem hS hSm y z' e.2] at h1
          have h2 : ξ.toFun e.1 = zGraph e.1 :=
            hξ.2 e.1 (mem_supp.mp (by rw [hsupp_z]; exact e.2))
          rw [h2] at h1
          simp only [zGraph, dite_eq_left e.2] at h1
          have hbeq := congrArg (· == .neg) h1
          cases hz'e : z' e <;> cases hze : z e <;> simp [hz'e, hze] at hbeq ⊢
        subst hz'
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, by rw [hval]; exact hξ.1⟩, hval⟩
    have hcard_dom : Fintype.card (RestrictedMatching U m S) = (restrictedSpace m zGraph).card := by
      rw [card_restrictedSpace hz_rest, hsupp_z]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Finset.sum_boole,
      Finset.sum_boole, hcard_emb, hcard_dom]
    simpa only [card_univ, Finset.filter_mem_eq_inter, Finset.univ_inter] using hglob
  -- Combine pointwise Jensen with fiber bound and take `p⁻¹`-th power
  have hexp_le : 𝔼 y : RestrictedMatching U m S, |discreteDeriv hS hSm (indicatorOf A) y| ^ p ≤
      (2 : ℝ) ^ S.card * 𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p := by
    calc 𝔼 y : RestrictedMatching U m S, |discreteDeriv hS hSm (indicatorOf A) y| ^ p
        ≤ 𝔼 y : RestrictedMatching U m S,
            𝔼 z : S → Bool, |indicatorOf A (embedMatching hS hSm y z)| ^ p :=
          expect_le_expect fun y _ => hpt y
      _ = 𝔼 z : S → Bool,
            𝔼 y : RestrictedMatching U m S, |indicatorOf A (embedMatching hS hSm y z)| ^ p :=
          Finset.expect_comm _ _ _
      _ ≤ 𝔼 _z : S → Bool,
            ((2 : ℝ) ^ S.card * 𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p) :=
          expect_le_expect fun z _ => hfiber z
      _ = (2 : ℝ) ^ S.card * 𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p :=
          Fintype.expect_const _
  rw [Cslib.lpNorm, Cslib.lpNorm]
  calc (𝔼 y : RestrictedMatching U m S, |discreteDeriv hS hSm (indicatorOf A) y| ^ p) ^ p⁻¹
      ≤ ((2 : ℝ) ^ S.card * 𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (Cslib.expect_abs_rpow_nonneg p _) hexp_le (by positivity)
    _ = ((2 : ℝ) ^ S.card) ^ p⁻¹ * (𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p) ^ p⁻¹ :=
        Real.mul_rpow (by positivity) (Cslib.expect_abs_rpow_nonneg p _)
    _ = ((2 : ℝ) ^ p⁻¹) ^ S.card * (𝔼 ξ : LabeledMatching U m, |indicatorOf A ξ| ^ p) ^ p⁻¹ := by
        rw [← Real.rpow_natCast (2 : ℝ) S.card, ← Real.rpow_mul (by norm_num),
          mul_comm (S.card : ℝ) p⁻¹, Real.rpow_mul (by norm_num), Real.rpow_natCast]

end DiscreteDerivatives

/-! ### Level-`d` Projections and Commutation with Derivatives -/

section LevelProjection

/-- The level-`d` subspace `𝒞^{U, m, d} = span {χ_S : S ∈ ℳ_{U, d}}`
(`global_hypercontractivity.tex:136-139`). -/
noncomputable def levelSubspace (U : Type*) [Fintype U] [DecidableEq U] (m d : ℕ) :
    Submodule ℝ (LabeledMatching U m → ℝ) :=
  Submodule.span ℝ ((fun S => matchingChar (m := m) S) '' (matchings U d : Set (Finset (Edge U))))

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Orthogonal projection `P_𝒞^{=d}[f](y) = ∑_{S ∈ ℳ_{U, d}} ⟨f, χ_S⟩ χ_S(y)`
(`global_hypercontractivity.tex:143-149`, `prop:formula-of-projection`). -/
noncomputable def levelProj {m : ℕ} (d : ℕ) (f : LabeledMatching U m → ℝ) :
    LabeledMatching U m → ℝ :=
  fun y => ∑ S ∈ matchings U d, innerProd f (matchingChar S) * matchingChar S y

/-- Formula for `levelProj`. -/
theorem levelProj_apply {m : ℕ} (d : ℕ) (f : LabeledMatching U m → ℝ) (y : LabeledMatching U m) :
    levelProj d f y = ∑ S ∈ matchings U d, innerProd f (matchingChar S) * matchingChar S y := by
  rfl

/-- `P_𝒞^{=d}[f]` lies in `𝒞^{U, m, d}`. -/
theorem levelProj_mem {m : ℕ} (d : ℕ) (f : LabeledMatching U m → ℝ) :
    levelProj d f ∈ levelSubspace U m d := by
  have hfun : levelProj d f =
      ∑ S ∈ matchings U d, innerProd f (matchingChar S) • matchingChar (m := m) S := by
    funext y
    simp [levelProj, Finset.sum_apply]
  rw [hfun]
  refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨S, hS, rfl⟩

/-- Orthogonality of `f - P_𝒞^{=d}[f]` to every `χ_T` (`T ∈ ℳ_{U, d}`). -/
theorem innerProd_sub_levelProj_char {m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    (f : LabeledMatching U m → ℝ) {T : Finset (Edge U)} (hT : T ∈ matchings U d) :
    innerProd (fun y => f y - levelProj d f y) (matchingChar T) = 0 := by
  have hproj : innerProd (levelProj d f) (matchingChar T) = innerProd f (matchingChar T) := by
    rw [innerProd]
    simp only [levelProj, Finset.sum_mul]
    rw [Finset.expect_sum_comm]
    have hterm (S : Finset (Edge U)) (hS : S ∈ matchings U d) :
        𝔼 y : LabeledMatching U m,
          innerProd f (matchingChar S) * matchingChar S y * matchingChar T y =
            innerProd f (matchingChar S) * (if S = T then 1 else 0) := by
      have hSLe : S ∈ matchingsLe U m := by
        rw [mem_matchingsLe]
        exact ⟨(mem_matchings.mp hS).1, (mem_matchings.mp hS).2.le.trans hdm⟩
      have hfact : (𝔼 y : LabeledMatching U m,
          innerProd f (matchingChar S) * matchingChar S y * matchingChar T y) =
          innerProd f (matchingChar S) *
            innerProd (matchingChar (m := m) S) (matchingChar (m := m) T) := by
        conv_rhs => arg 2; rw [innerProd]
        rw [Finset.mul_expect]
        refine expect_congr rfl fun y _ => by ring
      rw [hfact, prop_ortho_set hSLe hmn]
    rw [sum_congr rfl fun S hS => hterm S hS]
    simp [hT]
  simp only [innerProd, sub_mul, expect_sub_distrib]
  exact sub_eq_zero.mpr hproj.symm

/-- Parseval identity for `P_𝒞^{=d}[f]`: `‖P_𝒞^{=d}[f]‖₂² = ∑_{S ∈ ℳ_{U, d}} ⟨f, χ_S⟩²`. -/
theorem expect_sq_levelProj {m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    (f : LabeledMatching U m → ℝ) :
    𝔼 y : LabeledMatching U m, (levelProj d f y) ^ 2 =
      ∑ S ∈ matchings U d, innerProd f (matchingChar S) ^ 2 := by
  have h1 : 𝔼 y : LabeledMatching U m, (levelProj d f y) ^ 2 =
      innerProd (levelProj d f) (levelProj d f) := by
    simp [innerProd, sq]
  rw [h1, innerProd]
  conv_lhs =>
    arg 2; ext y
    rw [levelProj, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hswap : (𝔼 y : LabeledMatching U m,
      (∑ S ∈ matchings U d, innerProd f (matchingChar S) * matchingChar S y) *
        (innerProd f (matchingChar T) * matchingChar T y)) =
      innerProd f (matchingChar T) *
        ∑ S ∈ matchings U d, innerProd f (matchingChar S) *
          innerProd (matchingChar (m := m) S) (matchingChar (m := m) T) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    refine sum_congr rfl fun S _ => ?_
    conv_rhs => arg 2; arg 2; rw [innerProd]
    rw [Finset.mul_expect, Finset.mul_expect]
    refine expect_congr rfl fun y _ => by ring
  rw [hswap]
  have hsum : ∑ S ∈ matchings U d, innerProd f (matchingChar S) *
      innerProd (matchingChar (m := m) S) (matchingChar (m := m) T) =
        innerProd f (matchingChar T) := by
    have hterm (S : Finset (Edge U)) (hS : S ∈ matchings U d) :
        innerProd f (matchingChar S) *
            innerProd (matchingChar (m := m) S) (matchingChar (m := m) T) =
          innerProd f (matchingChar S) * (if S = T then 1 else 0) := by
      have hSLe : S ∈ matchingsLe U m := by
        rw [mem_matchingsLe]
        exact ⟨(mem_matchings.mp hS).1, (mem_matchings.mp hS).2.le.trans hdm⟩
      rw [prop_ortho_set hSLe hmn]
    rw [sum_congr rfl hterm]
    simp [hT]
  rw [hsum, sq]

/-- Self-adjointness / idempotence: `⟨f, P_𝒞^{=d}[f]⟩ = ‖P_𝒞^{=d}[f]‖₂²`. -/
theorem innerProd_levelProj_eq_expect_sq {m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    (f : LabeledMatching U m → ℝ) :
    innerProd f (levelProj d f) = 𝔼 y : LabeledMatching U m, (levelProj d f y) ^ 2 := by
  rw [expect_sq_levelProj hdm hmn, innerProd]
  simp only [levelProj, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have : 𝔼 y : LabeledMatching U m, f y * (innerProd f (matchingChar S) * matchingChar S y) =
      innerProd f (matchingChar S) * innerProd f (matchingChar S) := by
    conv_rhs => arg 2; rw [innerProd]
    rw [Finset.mul_expect]
    refine expect_congr rfl fun y _ => by ring
  rw [this, sq]

/-- Bessel's inequality: `‖P_𝒞^{=d}[f]‖₂² ≤ ‖f‖₂²`. -/
theorem expect_sq_levelProj_le {m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    (f : LabeledMatching U m → ℝ) :
    𝔼 y : LabeledMatching U m, (levelProj d f y) ^ 2 ≤ 𝔼 y : LabeledMatching U m, f y ^ 2 := by
  have hnonneg : 0 ≤ 𝔼 y : LabeledMatching U m, (f y - levelProj d f y) ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  have hexpand : 𝔼 y : LabeledMatching U m, (f y - levelProj d f y) ^ 2 =
      𝔼 y : LabeledMatching U m, f y ^ 2 -
        2 * innerProd f (levelProj d f) +
        𝔼 y : LabeledMatching U m, (levelProj d f y) ^ 2 := by
    simp only [sub_sq, expect_add_distrib, expect_sub_distrib, innerProd, Finset.mul_expect]
    have : 𝔼 y : LabeledMatching U m, 2 * f y * levelProj d f y =
        𝔼 y : LabeledMatching U m, 2 * (f y * levelProj d f y) :=
      expect_congr rfl fun y _ => by ring
    rw [this]
  rw [hexpand, innerProd_levelProj_eq_expect_sq hdm hmn] at hnonneg
  linarith

/-- Any `f ∈ 𝒞^{U, m, d}` equals its projection `P_𝒞^{=d}[f]`. -/
theorem levelProj_eq_self_of_mem {m d : ℕ} (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    {f : LabeledMatching U m → ℝ} (hf : f ∈ levelSubspace U m d) :
    levelProj d f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨T, hT, rfl⟩
    have hT' : T ∈ matchings U d := hT
    funext y
    simp only [levelProj]
    have hterm (S : Finset (Edge U)) (_hS : S ∈ matchings U d) :
        innerProd (matchingChar (m := m) T) (matchingChar (m := m) S) * matchingChar S y =
          (if T = S then 1 else 0) * matchingChar S y := by
      have hTLe : T ∈ matchingsLe U m := by
        rw [mem_matchingsLe]
        exact ⟨(mem_matchings.mp hT').1, (mem_matchings.mp hT').2.le.trans hdm⟩
      rw [prop_ortho_set hTLe hmn]
    rw [sum_congr rfl hterm]
    simp [hT']
  | zero =>
    funext y
    simp [levelProj, innerProd]
  | add x z _ _ ihx ihz =>
    funext y
    have h1 : levelProj d (x + z) y = levelProj d x y + levelProj d z y := by
      simp only [levelProj, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      have : innerProd (x + z) (matchingChar S) =
          innerProd x (matchingChar S) + innerProd z (matchingChar S) := by
        simp only [innerProd, Pi.add_apply, add_mul, expect_add_distrib]
      rw [this, add_mul]
    rw [h1, ihx, ihz]; rfl
  | smul c x _ ihx =>
    funext y
    have h1 : levelProj d (c • x) y = c * levelProj d x y := by
      simp only [levelProj, Finset.mul_sum]
      refine sum_congr rfl fun S _ => ?_
      have : innerProd (c • x) (matchingChar S) = c * innerProd x (matchingChar S) := by
        simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_expect]
        refine expect_congr rfl fun w _ => by ring
      rw [this, mul_assoc]
    rw [h1, ihx]; rfl

/-- Pulling back the edges of `M \ S` to `U \ N(S)`. -/
noncomputable def pullBackDiff (S M : Finset (Edge U)) :
    Finset (Edge {u : U // u ∉ incidentVertices S}) :=
  univ.filter fun e' => liftEdge e' ∈ M \ S

theorem map_pullBackDiff {S M : Finset (Edge U)} (hM : IsMatching M) (hSM : S ⊆ M) :
    (pullBackDiff S M).map (liftEdgeEmb fun u => u ∉ incidentVertices S) = M \ S := by
  ext e
  simp only [pullBackDiff, mem_map, mem_filter, mem_univ, true_and, liftEdgeEmb_apply]
  constructor
  · rintro ⟨e', he', rfl⟩; exact he'
  · intro he
    have hP : ∀ u ∈ e.1, u ∉ incidentVertices S := by
      intro u hu hinc
      obtain ⟨f, hfS, huf⟩ := mem_incidentVertices.mp hinc
      exact hM e (mem_sdiff.mp he).1 f (hSM hfS) (fun h => (mem_sdiff.mp he).2 (h ▸ hfS)) u hu huf
    exact ⟨unliftEdge e hP, by rwa [liftEdge_unliftEdge], liftEdge_unliftEdge e hP⟩

theorem card_pullBackDiff {S M : Finset (Edge U)} (hM : IsMatching M) (hSM : S ⊆ M) :
    (pullBackDiff S M).card = M.card - S.card := by
  have h := congrArg Finset.card (map_pullBackDiff hM hSM)
  rwa [card_map, card_sdiff_of_subset hSM] at h

theorem isMatching_pullBackDiff {S M : Finset (Edge U)} (hM : IsMatching M) :
    IsMatching (pullBackDiff S M) := by
  intro e₁ h₁ e₂ h₂ hne v hv₁ hv₂
  have h1 : liftEdge e₁ ∈ M := (mem_sdiff.mp (mem_filter.mp h₁).2).1
  have h2 : liftEdge e₂ ∈ M := (mem_sdiff.mp (mem_filter.mp h₂).2).1
  exact hM _ h1 _ h2 (fun h => hne (liftEdge_injective h)) v.1
    ((mem_liftEdge_iff e₁ v.1).mpr ⟨v.2, hv₁⟩) ((mem_liftEdge_iff e₂ v.1).mpr ⟨v.2, hv₂⟩)

/-- Pulling back `(S ∪ lift T) \ S` recovers `T`. -/
theorem pullBackDiff_union_lift {S : Finset (Edge U)}
    (T : Finset (Edge {u : U // u ∉ incidentVertices S})) :
    pullBackDiff S (S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) = T := by
  ext e'
  simp only [pullBackDiff, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, mem_map,
    liftEdgeEmb_apply]
  have hnotS : liftEdge e' ∉ S := liftEdge_not_mem_of_compl e'
  constructor
  · rintro ⟨h1 | ⟨e'', he'', heq⟩, _⟩
    · exact absurd h1 hnotS
    · exact liftEdge_injective heq ▸ he''
  · intro he'; exact ⟨Or.inr ⟨e', he', rfl⟩, hnotS⟩

/-- Derivative of a monomial `y^M` (`global_hypercontractivity.tex:153-183`). -/
theorem discreteDeriv_monomialEval {m : ℕ} {S M : Finset (Edge U)} (hS : IsMatching S)
    (hSm : S.card ≤ m) (hM : IsMatching M) (y : RestrictedMatching U m S) :
    discreteDeriv hS hSm (monomialEval M) y =
      if S ⊆ M then monomialEval (pullBackDiff S M) y else 0 := by
  simp only [discreteDeriv, monomialEval]
  by_cases hSM : S ⊆ M
  · simp only [hSM, ↓reduceIte]
    have hsplit (z : S → Bool) :
        ∏ e ∈ M, ((embedMatching hS hSm y z).toFun e).toReal =
          signProd S z * monomialEval (pullBackDiff S M) y := by
      rw [← Finset.prod_sdiff hSM, mul_comm]
      congr 1
      · simp only [signProd]
        rw [← Finset.prod_attach S (fun e => ((embedMatching hS hSm y z).toFun e).toReal)]
        refine prod_congr rfl fun e _ => ?_
        rw [embedMatching_apply_mem hS hSm y z e.2]
      · simp only [monomialEval]
        rw [← map_pullBackDiff hM hSM, Finset.prod_map]
        refine prod_congr rfl fun e' _ => ?_
        rw [liftEdgeEmb_apply, embedMatching_apply_lift]
    have hprod (z : S → Bool) :
        signProd S z * (∏ e ∈ M, ((embedMatching hS hSm y z).toFun e).toReal) =
          monomialEval (pullBackDiff S M) y := by
      rw [hsplit z, ← mul_assoc]
      have hsq : signProd S z * signProd S z = 1 := by
        rw [← sq, ← sq_abs, abs_signProd, one_pow]
      rw [hsq, one_mul]
    simp_rw [hprod]
    exact Fintype.expect_const _
  · simp only [hSM, ↓reduceIte]
    -- Case split on whether all edges of `M \ S` avoid `N(S)`
    by_cases hdisj : ∀ e ∈ M \ S, ∀ u ∈ e.1, u ∉ incidentVertices S
    · let c : ℝ := ∏ e ∈ M \ S,
        ((embedMatching hS hSm y (fun _ => false)).toFun e).toReal
      have hfact (z : S → Bool) :
          signProd S z * ∏ e ∈ M, ((embedMatching hS hSm y z).toFun e).toReal =
            c * ∏ e ∈ (univ.filter fun e : S => e.1 ∉ M), (EdgeLabel.ofBool (z e)).toReal := by
        have hMsplit : M = (M ∩ S) ∪ (M \ S) := by
          ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have hMd : Disjoint (M ∩ S) (M \ S) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hrest (e : Edge U) (he : e ∈ M \ S) :
            (embedMatching hS hSm y z).toFun e =
              (embedMatching hS hSm y (fun _ => false)).toFun e := by
          have hP := hdisj e he
          conv_lhs => rw [← liftEdge_unliftEdge e hP]
          conv_rhs => rw [← liftEdge_unliftEdge e hP]
          rw [embedMatching_apply_lift, embedMatching_apply_lift]
        have h1 : ∏ e ∈ M, ((embedMatching hS hSm y z).toFun e).toReal =
            (∏ e ∈ M ∩ S, ((embedMatching hS hSm y z).toFun e).toReal) * c := by
          conv_lhs => rw [hMsplit, prod_union hMd]
          congr 1
          exact prod_congr rfl fun e he => congrArg EdgeLabel.toReal (hrest e he)
        rw [h1]
        have h2 : signProd S z * (∏ e ∈ M ∩ S, ((embedMatching hS hSm y z).toFun e).toReal) =
            ∏ e ∈ (univ.filter fun e : S => e.1 ∉ M), (EdgeLabel.ofBool (z e)).toReal := by
          have hMS_eq : ∏ e ∈ M ∩ S, ((embedMatching hS hSm y z).toFun e).toReal =
              ∏ e ∈ (univ.filter fun e : S => e.1 ∈ M), (EdgeLabel.ofBool (z e)).toReal := by
            refine Finset.prod_bij (fun e he => ⟨e, (mem_inter.mp he).2⟩) ?_ ?_ ?_ ?_
            · intro e he; exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he).1⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro ⟨e, heS⟩ hmem; exact ⟨e, mem_inter.mpr ⟨(mem_filter.mp hmem).2, heS⟩, rfl⟩
            · intro e he; rw [embedMatching_apply_mem hS hSm y z (mem_inter.mp he).2]
          have hpart : (univ : Finset S) =
              (univ.filter fun e : S => e.1 ∈ M) ∪ (univ.filter fun e : S => e.1 ∉ M) := by
            ext e; simp [em]
          have hpd : Disjoint (univ.filter fun e : S => e.1 ∈ M)
              (univ.filter fun e : S => e.1 ∉ M) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have hsign_split : signProd S z =
              (∏ e ∈ (univ.filter fun e : S => e.1 ∈ M), (EdgeLabel.ofBool (z e)).toReal) *
                (∏ e ∈ (univ.filter fun e : S => e.1 ∉ M), (EdgeLabel.ofBool (z e)).toReal) := by
            simp only [signProd]
            conv_lhs => rw [hpart, prod_union hpd]
          have hsq : (∏ e ∈ (univ.filter fun e : S => e.1 ∈ M), (EdgeLabel.ofBool (z e)).toReal) *
              (∏ e ∈ (univ.filter fun e : S => e.1 ∈ M), (EdgeLabel.ofBool (z e)).toReal) = 1 := by
            rw [← prod_mul_distrib]
            refine prod_eq_one fun e _ => ?_
            cases z e <;> norm_num
          rw [hsign_split, hMS_eq, mul_right_comm, hsq, one_mul]
        calc signProd S z * ((∏ e ∈ M ∩ S, ((embedMatching hS hSm y z).toFun e).toReal) * c)
            = c * (signProd S z * ∏ e ∈ M ∩ S, ((embedMatching hS hSm y z).toFun e).toReal) := by
                ring
          _ = c * ∏ e ∈ (univ.filter fun e : S => e.1 ∉ M), (EdgeLabel.ofBool (z e)).toReal := by
                rw [h2]
      simp_rw [hfact]
      rw [← Finset.mul_expect, expect_prod_sign_eq_ite]
      have hne : (univ.filter fun e : S => e.1 ∉ M) ≠ ∅ := by
        rw [Finset.not_subset] at hSM
        obtain ⟨e, heS, henM⟩ := hSM
        exact Finset.Nonempty.ne_empty ⟨⟨e, heS⟩, mem_filter.mpr ⟨mem_univ _, henM⟩⟩
      simp only [hne, ↓reduceIte, mul_zero]
    · push Not at hdisj
      obtain ⟨e, he, u, hue, huinc⟩ := hdisj
      have hzero (z : S → Bool) :
          signProd S z * ∏ f ∈ M, ((embedMatching hS hSm y z).toFun f).toReal = 0 := by
        have he1 : e ∉ S := (mem_sdiff.mp he).2
        have he2 : ¬∀ v ∈ e.1, v ∉ incidentVertices S := fun hall => hall u hue huinc
        have h0 : ((embedMatching hS hSm y z).toFun e).toReal = 0 := by
          rw [embedMatching_apply_other hS hSm y z he1 he2]; rfl
        rw [prod_eq_zero (mem_sdiff.mp he).1 h0, mul_zero]
      simp [hzero]

/-- **Proposition 4.11** (`global_hypercontractivity.tex:153-183`,
`prop:derivative-for-pure-functions`): derivative of a matching character `χ_M`. -/
theorem derivative_for_pure_functions {m : ℕ} {S M : Finset (Edge U)}
    (hS : IsMatching S) (hSm : S.card ≤ m) (hM : M ∈ matchingsLe U m)
    (hmn : 2 * m ≤ Fintype.card U) (y : RestrictedMatching U m S) :
    discreteDeriv hS hSm (matchingChar (m := m) M) y =
      if S ⊆ M then
        (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) *
          matchingChar (m := m - S.card) (pullBackDiff S M) y
      else 0 := by
  have hfun : matchingChar (m := m) M =
      fun x => (psi (Fintype.card U) m M.card) ^ (-(1 / 2 : ℝ)) * monomialEval M x := rfl
  rw [hfun, discreteDeriv_const_mul, discreteDeriv_monomialEval hS hSm (mem_matchingsLe.mp hM).1]
  split_ifs with hSM
  · simp only [matchingChar, ← mul_assoc]
    congr 1
    rw [card_compl_incidentVertices hS, card_pullBackDiff (mem_matchingsLe.mp hM).1 hSM]
    have hmul : psi (Fintype.card U) m S.card *
        psi (Fintype.card U - 2 * S.card) (m - S.card) (M.card - S.card) =
        psi (Fintype.card U) m M.card :=
      psi_mul_psi (card_le_card hSM) (mem_matchingsLe.mp hM).2 hmn
    have hpos1 : 0 < psi (Fintype.card U) m S.card := psi_pos hSm hmn
    have hpos2 : 0 < psi (Fintype.card U - 2 * S.card) (m - S.card) (M.card - S.card) :=
      psi_pos (by have := (mem_matchingsLe.mp hM).2; omega) (by omega)
    rw [← hmul, Real.mul_rpow hpos1.le hpos2.le]
  · ring

/-- Fourier coefficients of a discrete derivative:
`⟨D_S[f], χ_T⟩ = Ψ(|U|, m, |S|)^{-1/2} ⟨f, χ_{S ∪ lift T}⟩`
(`global_hypercontractivity.tex:199-208`). -/
theorem innerProd_discreteDeriv_matchingChar {m d : ℕ} {S : Finset (Edge U)}
    (hS : IsMatching S) (hSd : S.card ≤ d) (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    (f : LabeledMatching U m → ℝ)
    {T : Finset (Edge {u : U // u ∉ incidentVertices S})}
    (hT : T ∈ matchings {u : U // u ∉ incidentVertices S} (d - S.card)) :
    innerProd (discreteDeriv hS (hSd.trans hdm) f) (matchingChar T) =
      (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) *
        innerProd f (matchingChar (S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S))) := by
  have hSm : S.card ≤ m := hSd.trans hdm
  have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
  have hrem : 2 * (m - S.card) ≤ Fintype.card {u : U // u ∉ incidentVertices S} := by
    rw [card_compl_incidentVertices hS]; omega
  have : Nonempty (RestrictedMatching U m S) := nonempty_labeledMatching_of_le _ hrem
  set M := S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)
  have hdisj : Disjoint S (T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) := by
    rw [Finset.disjoint_left]
    intro e heS heT
    rcases mem_map.mp heT with ⟨e', _, rfl⟩
    rw [liftEdgeEmb_apply] at heS
    exact liftEdge_not_mem_of_compl e' heS
  have hMcard : M.card = d := by
    rw [card_union_of_disjoint hdisj, card_map, (mem_matchings.mp hT).2, Nat.add_sub_of_le hSd]
  have hTcard : T.card = d - S.card := (mem_matchings.mp hT).2
  have hexp_eq :
      𝔼 y : RestrictedMatching U m S, 𝔼 z : S → Bool,
        f (embedMatching hS hSm y z) * (signProd S z * monomialEval T y) =
      (psi (Fintype.card U) m S.card)⁻¹ *
        𝔼 ξ : LabeledMatching U m, f ξ * monomialEval M ξ := by
    have hmon (y : RestrictedMatching U m S) (z : S → Bool) :
        monomialEval M (embedMatching hS hSm y z) = signProd S z * monomialEval T y := by
      simp only [M, monomialEval, prod_union hdisj, prod_map, liftEdgeEmb_apply]
      congr 1
      · simp only [signProd]
        rw [← Finset.prod_attach S (fun e => ((embedMatching hS hSm y z).toFun e).toReal)]
        refine prod_congr rfl fun e _ => ?_
        rw [embedMatching_apply_mem hS hSm y z e.2]
      · refine prod_congr rfl fun e' _ => ?_
        rw [embedMatching_apply_lift]
    have hsum_eq :
        ∑ ξ : LabeledMatching U m, f ξ * monomialEval M ξ =
          ∑ p : RestrictedMatching U m S × (S → Bool),
            f (embedMatching hS hSm p.1 p.2) * (signProd S p.2 * monomialEval T p.1) := by
      have hzero : ∀ ξ : LabeledMatching U m, ¬(S ⊆ supp ξ.toFun) →
          f ξ * monomialEval M ξ = 0 := by
        intro ξ hnot
        rw [Finset.not_subset] at hnot
        obtain ⟨e, heS, hen⟩ := hnot
        have hz : ξ.toFun e = .zero := by by_contra hne; exact hen (mem_supp.mpr hne)
        have hmon0 : monomialEval M ξ = 0 :=
          prod_eq_zero (mem_union_left _ heS) (by simp [hz])
        rw [hmon0, mul_zero]
      rw [← Finset.sum_filter_of_ne (p := fun ξ : LabeledMatching U m => S ⊆ supp ξ.toFun)
        fun ξ _ hne => by by_contra hnot; exact hne (hzero ξ hnot)]
      symm
      refine Finset.sum_bij (fun p _ => embedMatching hS hSm p.1 p.2) ?_ ?_ ?_ ?_
      · intro p _
        exact mem_filter.mpr ⟨mem_univ _, by rw [supp_embedMatching]; exact subset_union_left⟩
      · intro p₁ _ p₂ _ h; exact embedMatching_injective hS hSm h
      · intro ξ hξ
        obtain ⟨p, hp⟩ := (embedMatchingEquiv hS hSm).surjective ⟨ξ, (mem_filter.mp hξ).2⟩
        exact ⟨p, mem_univ _, by
          have := congrArg Subtype.val hp
          simpa only [embedMatchingEquiv_apply] using this⟩
      · intro ⟨y, z⟩ _; rw [hmon y z]
    have hcard_ratio :
        ((Fintype.card (RestrictedMatching U m S) * Fintype.card (S → Bool) : ℕ) : ℝ) /
          (Fintype.card (LabeledMatching U m) : ℝ) = psi (Fintype.card U) m S.card := by
      have hfilt : (univ.filter fun ξ : LabeledMatching U m => S ⊆ supp ξ.toFun).card =
          Fintype.card (RestrictedMatching U m S) * Fintype.card (S → Bool) := by
        rw [← Fintype.card_subtype, ← Fintype.card_congr (embedMatchingEquiv hS hSm),
          Fintype.card_prod]
      rw [← hfilt, card_filter_supset_labeledMatching_div hS hSm hmn]
    have hprod_exp :
        𝔼 y : RestrictedMatching U m S, 𝔼 z : S → Bool,
          f (embedMatching hS hSm y z) * (signProd S z * monomialEval T y) =
        𝔼 p : RestrictedMatching U m S × (S → Bool),
          f (embedMatching hS hSm p.1 p.2) * (signProd S p.2 * monomialEval T p.1) :=
      (Fintype.expect_prod_type (f := fun p : RestrictedMatching U m S × (S → Bool) =>
        f (embedMatching hS hSm p.1 p.2) * (signProd S p.2 * monomialEval T p.1))).symm
    rw [hprod_exp, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum_eq,
      Fintype.card_prod]
    have hpos1 : (0 : ℝ) <
        (Fintype.card (RestrictedMatching U m S) * Fintype.card (S → Bool) : ℕ) := by
      exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hpos2 : (0 : ℝ) < (Fintype.card (LabeledMatching U m) : ℕ) := by
      exact_mod_cast (Fintype.card_pos (α := LabeledMatching U m))
    have hpsi_pos : 0 < psi (Fintype.card U) m S.card := psi_pos hSm hmn
    rw [← hcard_ratio]
    push_cast
    field_simp
  simp only [innerProd, discreteDeriv, matchingChar]
  have hL : (𝔼 y : RestrictedMatching U m S,
      (𝔼 z : S → Bool, signProd S z * f (embedMatching hS hSm y z)) *
        ((psi (Fintype.card {u : U // u ∉ incidentVertices S}) (m - S.card) T.card) ^
          (-(1 / 2 : ℝ)) * monomialEval T y)) =
      (psi (Fintype.card U - 2 * S.card) (m - S.card) (d - S.card)) ^ (-(1 / 2 : ℝ)) *
        (𝔼 y : RestrictedMatching U m S, 𝔼 z : S → Bool,
          f (embedMatching hS hSm y z) * (signProd S z * monomialEval T y)) := by
    rw [card_compl_incidentVertices hS, hTcard, Finset.mul_expect]
    refine expect_congr rfl fun y _ => ?_
    rw [Finset.expect_mul, Finset.mul_expect]
    refine expect_congr rfl fun z _ => by ring
  have hR : (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) *
      (𝔼 ξ : LabeledMatching U m, f ξ * ((psi (Fintype.card U) m M.card) ^ (-(1 / 2 : ℝ)) *
        monomialEval M ξ)) =
      (psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) *
        (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ)) *
        (𝔼 ξ : LabeledMatching U m, f ξ * monomialEval M ξ) := by
    rw [hMcard, Finset.mul_expect, Finset.mul_expect]
    refine expect_congr rfl fun ξ _ => by ring
  rw [hL, hexp_eq, hR, ← mul_assoc]
  congr 1
  have hmul : psi (Fintype.card U) m S.card *
      psi (Fintype.card U - 2 * S.card) (m - S.card) (d - S.card) =
      psi (Fintype.card U) m d := psi_mul_psi hSd hdm hmn
  have hpos1 : 0 < psi (Fintype.card U) m S.card := psi_pos hSm hmn
  have hpos2 : 0 < psi (Fintype.card U - 2 * S.card) (m - S.card) (d - S.card) :=
    psi_pos (by omega) (by omega)
  rw [← hmul, Real.mul_rpow hpos1.le hpos2.le, ← mul_assoc, ← Real.rpow_add hpos1,
    show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_comm]

/-- Joining a matching `S` with a lifted matching `T` on `U \ N(S)` yields a matching of size
`d`. -/
theorem union_lift_mem_matchings {d : ℕ} {S : Finset (Edge U)} (hS : IsMatching S)
    (hSd : S.card ≤ d) {T : Finset (Edge {u : U // u ∉ incidentVertices S})}
    (hT : T ∈ matchings {u : U // u ∉ incidentVertices S} (d - S.card)) :
    S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S) ∈ matchings U d := by
  have hdisj : Disjoint S (T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) := by
    rw [Finset.disjoint_left]
    intro e heS heT
    rcases mem_map.mp heT with ⟨e', _, rfl⟩
    rw [liftEdgeEmb_apply] at heS
    exact liftEdge_not_mem_of_compl e' heS
  rw [mem_matchings]
  refine ⟨?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ hne u hu₁ hu₂
    rcases mem_union.mp h₁ with h₁S | h₁T <;> rcases mem_union.mp h₂ with h₂S | h₂T
    · exact hS e₁ h₁S e₂ h₂S hne u hu₁ hu₂
    · rcases mem_map.mp h₂T with ⟨e₂', _, rfl⟩
      rw [liftEdgeEmb_apply] at hu₂
      exact ((mem_liftEdge_iff e₂' u).mp hu₂).1 (mem_incidentVertices.mpr ⟨e₁, h₁S, hu₁⟩)
    · rcases mem_map.mp h₁T with ⟨e₁', _, rfl⟩
      rw [liftEdgeEmb_apply] at hu₁
      exact ((mem_liftEdge_iff e₁' u).mp hu₁).1 (mem_incidentVertices.mpr ⟨e₂, h₂S, hu₂⟩)
    · rcases mem_map.mp h₁T with ⟨e₁', he₁', rfl⟩
      rcases mem_map.mp h₂T with ⟨e₂', he₂', rfl⟩
      rw [liftEdgeEmb_apply] at hu₁ hu₂
      obtain ⟨hu, hu₁'⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
      obtain ⟨_, hu₂'⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
      exact (mem_matchings.mp hT).1 e₁' he₁' e₂' he₂' (fun h => hne (by rw [h])) ⟨u, hu⟩ hu₁' hu₂'
  · rw [card_union_of_disjoint hdisj, card_map, (mem_matchings.mp hT).2, Nat.add_sub_of_le hSd]

/-- **Lemma 4.12** (`global_hypercontractivity.tex:188-211`,
`lem:derivative-projection-commute`): `D_S[P_𝒞^{=d}[f]] = P_𝒞^{=d-|S|}[D_S[f]]`. -/
theorem derivative_projection_commute {m d : ℕ} {S : Finset (Edge U)}
    (hS : IsMatching S) (hSd : S.card ≤ d) (hdm : d ≤ m) (hmn : 2 * m ≤ Fintype.card U)
    (f : LabeledMatching U m → ℝ) :
    discreteDeriv hS (hSd.trans hdm) (levelProj d f) =
      levelProj (d - S.card) (discreteDeriv hS (hSd.trans hdm) f) := by
  have hSm : S.card ≤ m := hSd.trans hdm
  funext y
  have hfun : levelProj d f =
      fun x => ∑ M ∈ matchings U d, innerProd f (matchingChar M) * matchingChar M x := rfl
  rw [hfun, discreteDeriv_sum]
  simp only [levelProj]
  have hterm (M : Finset (Edge U)) (hM : M ∈ matchings U d) :
      discreteDeriv hS hSm (fun x => innerProd f (matchingChar M) * matchingChar M x) y =
        if S ⊆ M then
          innerProd f (matchingChar M) *
            ((psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ)) *
              matchingChar (m := m - S.card) (pullBackDiff S M) y)
        else 0 := by
    rw [discreteDeriv_const_mul]
    have hMLe : M ∈ matchingsLe U m :=
      mem_matchingsLe.mpr ⟨(mem_matchings.mp hM).1, (mem_matchings.mp hM).2.le.trans hdm⟩
    rw [derivative_for_pure_functions hS hSm hMLe hmn y]
    split_ifs <;> simp
  rw [sum_congr rfl hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun T _ => S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S))
    ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨union_lift_mem_matchings hS hSd hT, subset_union_left⟩
  · intro T₁ _ T₂ _ h
    have := congrArg (pullBackDiff S) h
    rwa [pullBackDiff_union_lift, pullBackDiff_union_lift] at this
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMd, hSM⟩
    refine ⟨pullBackDiff S M, ?_, ?_⟩
    · rw [mem_matchings]
      exact ⟨isMatching_pullBackDiff (mem_matchings.mp hMd).1, by
        rw [card_pullBackDiff (mem_matchings.mp hMd).1 hSM, (mem_matchings.mp hMd).2]⟩
    · rw [map_pullBackDiff (mem_matchings.mp hMd).1 hSM, Finset.union_sdiff_of_subset hSM]
  · intro T hT
    rw [pullBackDiff_union_lift, innerProd_discreteDeriv_matchingChar hS hSd hdm hmn f hT]
    ring

end LevelProjection

end Papers.arxiv_2503_23404
