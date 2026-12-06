module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.BarComplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tensor Chain Complex `C_*(X) ⊗ C_*(X)`, Alexander–Whitney Diagonal, and Contraction on `EG ⊗ EG`

Constructs the tensor product chain complex `PairChain X R n` (`(C_*(X; R) ⊗ C_*(X; R))_n`), its
boundary `pairBdry`, tensor insertion `pairTensor`, Alexander–Whitney chain map `awChain`,
cochain pairing `evalPair` (satisfying `evalPair_awChain` and `evalPair_pairBdry_of_cocycles`),
and the explicit contracting homotopy `pairContract` on `PairChain (barSimplicialSet G) R n`.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-- Basis element `⟨a, σ, τ⟩` of degree `n` in `C_*(X) ⊗ C_*(X)` with `a + (n - a) = n`. -/
abbrev PairSimplex (X : SemiSimplicialSet) (n : ℕ) : Type :=
  (a : Fin (n + 1)) × X.Simplex a.val × X.Simplex (n - a.val)

/-- Degree-`n` chains in the tensor product complex `C_*(X; R) ⊗ C_*(X; R)`. -/
abbrev PairChain (X : SemiSimplicialSet) (R : Type*) [Semiring R] (n : ℕ) : Type _ :=
  PairSimplex X n →₀ R

/-- Diagonal `G`-action on `PairChain X R n`. -/
noncomputable def pairAct {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G)
    (z : PairChain X R n) : PairChain X R n :=
  z.sum fun x r ↦ Finsupp.single ⟨x.1, aX.act g x.2.1, aX.act g x.2.2⟩ r

/-- Augmentation of `PairChain X R 0`. -/
noncomputable def pairAug (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    (z : PairChain X R 0) : R :=
  z.sum fun _ r ↦ r

/-- Bilinear insertion `C_p(X) × C_q(X) → (C_*(X) ⊗ C_*(X))_n` for `p + q = n`. -/
noncomputable def pairTensor (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (c₁ : SChain X R p) (c₂ : SChain X R q) : PairChain X R n :=
  c₁.sum fun σ r₁ ↦ c₂.sum fun τ r₂ ↦
    Finsupp.single ⟨⟨p, by omega⟩, σ, X.map (eqEmb (by omega : n - p = q)) τ⟩ (r₁ * r₂)

/-- Tensor boundary of a single basis pair `⟨a, σ, τ⟩` of degree `n + 1`. -/
noncomputable def pairBdryCell (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (x : PairSimplex X (n + 1)) : PairChain X R n :=
  (if ha : 0 < x.1.val then
    ∑ i : Fin (x.1.val - 1 + 2),
      Finsupp.single
        ⟨⟨x.1.val - 1, by omega⟩,
          X.face i (X.map (eqEmb (by omega : x.1.val - 1 + 1 = x.1.val)) x.2.1),
          X.map (eqEmb (by omega : n - (x.1.val - 1) = n + 1 - x.1.val)) x.2.2⟩
        ((-1 : R) ^ i.val)
  else 0) +
  (if hb : x.1.val ≤ n then
    ∑ j : Fin (n - x.1.val + 2),
      Finsupp.single
        ⟨⟨x.1.val, by omega⟩,
          x.2.1,
          X.face j (X.map (eqEmb (by omega : (n - x.1.val) + 1 = n + 1 - x.1.val)) x.2.2)⟩
        ((-1 : R) ^ x.1.val * (-1 : R) ^ j.val)
  else 0)

/-- Boundary operator `∂_⊗ : PairChain X R (n + 1) → PairChain X R n`. -/
noncomputable def pairBdry (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (z : PairChain X R (n + 1)) : PairChain X R n :=
  z.sum fun x r ↦ r • pairBdryCell X R x

/-- Alexander–Whitney chain diagonal `AW : SChain X R n → PairChain X R n`. -/
noncomputable def awChain (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (c : SChain X R n) : PairChain X R n :=
  c.sum fun σ r ↦
    ∑ a : Fin (n + 1),
      Finsupp.single
        ⟨a, X.map (frontEmb a.val (by omega)) σ,
          X.map (backEmb a.val (n - a.val) (by omega)) σ⟩ r

/-- Bilinear evaluation of cochains `(φ, ψ)` (degrees `p + q = n`) on `PairChain X R n`. -/
noncomputable def evalPair {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q)
    (z : PairChain X R n) : R :=
  z.sum fun x r ↦
    if hx : x.1.val = p then
      r * (φ (X.map (eqEmb hx.symm) x.2.1) * ψ (X.map (eqEmb (by omega : q = n - x.1.val)) x.2.2))
    else 0

private theorem finset_smul_sum {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (s : Finset ι) (f : ι → M) :
    r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, smul_add, ih, Finset.sum_insert ha]

private theorem evalSCochain_zero_cochain {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (c : SChain X R q) :
    evalSCochain (0 : SCochain X R q) c = 0 := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [evalSCochain_add, h₁, h₂, add_zero]
  · intro σ r; rw [evalSCochain_single, Pi.zero_apply, mul_zero]

private theorem map_eqEmb_refl (X : SemiSimplicialSet) {q : ℕ} (σ : X.Simplex q) :
    X.map (eqEmb rfl) σ = σ := by
  have hrefl : eqEmb (rfl : q = q) = RelEmbedding.refl (· ≤ ·) := by
    apply RelEmbedding.ext; intro i; apply Fin.ext; rfl
  rw [hrefl, X.map_id]

private theorem map_eqEmb_comp (X : SemiSimplicialSet) {p q r : ℕ} (h1 : p = q) (h2 : q = r)
    (σ : X.Simplex r) :
    X.map (eqEmb h1) (X.map (eqEmb h2) σ) = X.map (eqEmb (h1.trans h2)) σ := by
  rw [← X.map_comp]
  congr 1

private theorem face_map_eqEmb (X : SemiSimplicialSet) {p q : ℕ} (h : p + 1 = q + 1)
    (i : Fin (p + 2)) (σ : X.Simplex (q + 1)) :
    X.face i (X.map (eqEmb h) σ) =
      X.map (eqEmb (by omega : p = q)) (X.face ⟨i.val, by omega⟩ σ) := by
  rw [SemiSimplicialSet.face_map, SemiSimplicialSet.map_face]
  congr 1
  apply RelEmbedding.ext; intro k; apply Fin.ext
  simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
    eqEmb_apply, Fin.succAbove]
  split_ifs <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, eqEmb_apply] at * <;> omega

/-- Zero preservation of `pairAct`. -/
@[simp]
theorem pairAct_zero {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G) :
    pairAct aX g (0 : PairChain X R n) = 0 := by
  change (0 : PairChain X R n).sum
    (fun x r ↦ Finsupp.single ⟨x.1, aX.act g x.2.1, aX.act g x.2.2⟩ r) = 0
  exact Finsupp.sum_zero_index

/-- Additivity of `pairAct`. -/
theorem pairAct_add {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G)
    (z₁ z₂ : PairChain X R n) :
    pairAct aX g (z₁ + z₂) = pairAct aX g z₁ + pairAct aX g z₂ := by
  change (z₁ + z₂).sum
    (fun x r ↦ Finsupp.single (⟨x.1, aX.act g x.2.1, aX.act g x.2.2⟩ : PairSimplex X n) r) =
    pairAct aX g z₁ + pairAct aX g z₂
  exact Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _)
    (fun _ _ _ ↦ Finsupp.single_add _ _ _)

/-- Action of `pairAct` on a single basis pair. -/
theorem pairAct_single {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G)
    (x : PairSimplex X n) (r : R) :
    pairAct aX g (Finsupp.single x r) = Finsupp.single ⟨x.1, aX.act g x.2.1, aX.act g x.2.2⟩ r := by
  change (Finsupp.single x r).sum
    (fun y s ↦ Finsupp.single (⟨y.1, aX.act g y.2.1, aX.act g y.2.2⟩ : PairSimplex X n) s) = _
  exact Finsupp.sum_single_index (Finsupp.single_zero _)

/-- Scalar linearity of `pairAct`. -/
theorem pairAct_smul {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G)
    (a : R) (z : PairChain X R n) :
    pairAct aX g (a • z) = a • pairAct aX g z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, pairAct_add aX, pairAct_add aX, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, pairAct_single aX, pairAct_single aX,
      Finsupp.smul_single, smul_eq_mul]

/-- Zero group element acts trivially via `pairAct`. -/
theorem pairAct_zero_group {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (z : PairChain X R n) :
    pairAct aX 0 z = z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [pairAct_add, h₁, h₂]
  · intro x r; rw [pairAct_single, aX.act_zero, aX.act_zero]

/-- Associativity of `pairAct`. -/
theorem pairAct_pairAct {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g h : G) (z : PairChain X R n) :
    pairAct aX g (pairAct aX h z) = pairAct aX (g + h) z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [pairAct_add, pairAct_add, pairAct_add, h₁, h₂]
  · intro x r; rw [pairAct_single, pairAct_single, pairAct_single, aX.act_add, aX.act_add]

/-- Zero preservation of `pairAug`. -/
@[simp]
theorem pairAug_zero (X : SemiSimplicialSet) (R : Type*) [CommRing R] :
    pairAug X R (0 : PairChain X R 0) = 0 := by
  change (0 : PairChain X R 0).sum (fun _ r ↦ r) = 0
  exact Finsupp.sum_zero_index

/-- Additivity of `pairAug`. -/
theorem pairAug_add (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    (z₁ z₂ : PairChain X R 0) :
    pairAug X R (z₁ + z₂) = pairAug X R z₁ + pairAug X R z₂ := by
  change (z₁ + z₂ : PairChain X R 0).sum (fun _ r ↦ r) = _
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Action of `pairAug` on a single basis pair. -/
theorem pairAug_single (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    (x : PairSimplex X 0) (r : R) :
    pairAug X R (Finsupp.single x r) = r := by
  change (Finsupp.single x r : PairChain X R 0).sum (fun _ s ↦ s) = r
  exact Finsupp.sum_single_index rfl

/-- Zero preservation of `pairBdry`. -/
@[simp]
theorem pairBdry_zero (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ} :
    pairBdry X R (0 : PairChain X R (n + 1)) = 0 := by
  change (0 : PairChain X R (n + 1)).sum (fun x r ↦ r • pairBdryCell X R x) = 0
  exact Finsupp.sum_zero_index

/-- Additivity of `pairBdry`. -/
theorem pairBdry_add (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (z₁ z₂ : PairChain X R (n + 1)) :
    pairBdry X R (z₁ + z₂) = pairBdry X R z₁ + pairBdry X R z₂ := by
  change (z₁ + z₂).sum (fun x r ↦ r • pairBdryCell X R x) = _
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Action of `pairBdry` on a single basis pair. -/
theorem pairBdry_single (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (x : PairSimplex X (n + 1)) (r : R) :
    pairBdry X R (Finsupp.single x r) = r • pairBdryCell X R x := by
  change (Finsupp.single x r).sum (fun y s ↦ s • pairBdryCell X R y) = _
  exact Finsupp.sum_single_index (zero_smul R _)

/-- Scalar linearity of `pairBdry`. -/
theorem pairBdry_smul (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (a : R) (z : PairChain X R (n + 1)) :
    pairBdry X R (a • z) = a • pairBdry X R z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, pairBdry_add X, pairBdry_add X, smul_add, h₁, h₂]
  · intro x r; rw [Finsupp.smul_single, smul_eq_mul, pairBdry_single X, pairBdry_single X, mul_smul]

/-- Subtraction linearity of `pairBdry`. -/
theorem pairBdry_sub (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (z₁ z₂ : PairChain X R (n + 1)) :
    pairBdry X R (z₁ - z₂) = pairBdry X R z₁ - pairBdry X R z₂ := by
  have hneg : pairBdry X R (-z₂) = -pairBdry X R z₂ := by
    simpa using pairBdry_smul X R (-1 : R) z₂
  rw [sub_eq_add_neg, pairBdry_add, hneg, ← sub_eq_add_neg]

/-- `pairAct` commutes with `pairBdry`. -/
theorem pairAct_pairBdry {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G) (z : PairChain X R (n + 1)) :
    pairAct aX g (pairBdry X R z) = pairBdry X R (pairAct aX g z) := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [pairBdry_add, pairAct_add, pairAct_add, pairBdry_add, h₁, h₂]
  · intro x r
    rw [pairBdry_single, pairAct_smul, pairAct_single, pairBdry_single]
    congr 1
    unfold pairBdryCell
    rw [pairAct_add]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → PairChain X R n),
        pairAct aX g (∑ i ∈ s, f i) = ∑ i ∈ s, pairAct aX g (f i) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, pairAct_add, ih, Finset.sum_insert ha]
    congr 1
    · split_ifs
      · rw [hsum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pairAct_single]
        simp only [aX.act_face, aX.act_map]
      · simp
    · split_ifs
      · rw [hsum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pairAct_single]
        simp only [aX.act_face, aX.act_map]
      · simp

/-- `pairAct` preserves `pairAug`. -/
theorem pairAug_pairAct {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) (g : G) (z : PairChain X R 0) :
    pairAug X R (pairAct aX g z) = pairAug X R z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [pairAct_add aX, pairAug_add, pairAug_add, h₁, h₂]
  · intro x r; rw [pairAct_single aX, pairAug_single, pairAug_single]

/-- Left-zero preservation of `pairTensor`. -/
@[simp]
theorem pairTensor_zero_left (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (c₂ : SChain X R q) :
    pairTensor X R hpq 0 c₂ = 0 := by
  change (0 : SChain X R p).sum _ = 0
  exact Finsupp.sum_zero_index

/-- Right-zero preservation of `pairTensor`. -/
@[simp]
theorem pairTensor_zero_right (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (c₁ : SChain X R p) :
    pairTensor X R hpq c₁ 0 = 0 := by
  change c₁.sum (fun σ r₁ ↦ (0 : SChain X R q).sum _) = 0
  simp

/-- Left additivity of `pairTensor`. -/
theorem pairTensor_add_left (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (c₁ c₁' : SChain X R p) (c₂ : SChain X R q) :
    pairTensor X R hpq (c₁ + c₁') c₂ = pairTensor X R hpq c₁ c₂ + pairTensor X R hpq c₁' c₂ := by
  change (c₁ + c₁' : SChain X R p).sum _ = _
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun σ a b ↦ ?_)
  refine Finsupp.induction_linear c₂ ?_ ?_ ?_
  · simp
  · intro d₁ d₂ h₁ h₂
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      h₁, h₂]
    abel
  · intro τ r
    simp [add_mul, Finsupp.single_add]

/-- Right additivity of `pairTensor`. -/
theorem pairTensor_add_right (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (c₁ : SChain X R p) (c₂ c₂' : SChain X R q) :
    pairTensor X R hpq c₁ (c₂ + c₂') = pairTensor X R hpq c₁ c₂ + pairTensor X R hpq c₁ c₂' := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro a₁ a₂ h₁ h₂
    rw [pairTensor_add_left X, pairTensor_add_left X, pairTensor_add_left X, h₁, h₂]
    abel
  · intro σ r
    unfold pairTensor
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])

/-- Evaluation of `pairTensor` on two basis chains. -/
theorem pairTensor_single (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (σ : X.Simplex p) (r₁ : R) (τ : X.Simplex q) (r₂ : R) :
    pairTensor X R hpq (Finsupp.single σ r₁) (Finsupp.single τ r₂) =
      Finsupp.single ⟨⟨p, by omega⟩, σ, X.map (eqEmb (by omega : n - p = q)) τ⟩ (r₁ * r₂) := by
  change (Finsupp.single σ r₁ : SChain X R p).sum _ = _
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Left scalar linearity of `pairTensor`. -/
theorem pairTensor_smul_left (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (a : R) (c₁ : SChain X R p) (c₂ : SChain X R q) :
    pairTensor X R hpq (a • c₁) c₂ = a • pairTensor X R hpq c₁ c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [smul_add, pairTensor_add_left X, pairTensor_add_left X, smul_add, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right X, pairTensor_add_right X, smul_add, hx, hy]
    · intro τ r₂
      rw [Finsupp.smul_single, smul_eq_mul, pairTensor_single X, pairTensor_single X,
        Finsupp.smul_single, smul_eq_mul, mul_assoc]

/-- Right scalar linearity of `pairTensor`. -/
theorem pairTensor_smul_right (X : SemiSimplicialSet) (R : Type*) [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (a : R) (c₁ : SChain X R p) (c₂ : SChain X R q) :
    pairTensor X R hpq c₁ (a • c₂) = a • pairTensor X R hpq c₁ c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left X, pairTensor_add_left X, smul_add, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [smul_add, pairTensor_add_right X, pairTensor_add_right X, smul_add, hx, hy]
    · intro τ r₂
      rw [Finsupp.smul_single, smul_eq_mul, pairTensor_single X, pairTensor_single X,
        Finsupp.smul_single, smul_eq_mul]
      congr 1; ring

/-- `pairAct` on `pairTensor` acts on both factors. -/
theorem pairAct_pairTensor {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {p q n : ℕ} (hpq : p + q = n)
    (g : G) (c₁ : SChain X R p) (c₂ : SChain X R q) :
    pairAct aX g (pairTensor X R hpq c₁ c₂) =
      pairTensor X R hpq (actSChain aX g c₁) (actSChain aX g c₂) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, pairAct_add, actSChain_add, pairTensor_add_left, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, pairAct_add, actSChain_add, pairTensor_add_right, hx, hy]
    · intro τ r₂
      rw [pairTensor_single, pairAct_single, actSChain_single, actSChain_single,
        pairTensor_single, aX.act_map]

/-- Tensor boundary formula on `pairTensor` in degree `(0, q + 1)`. -/
theorem pairBdry_pairTensor_zero_succ (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    {q n : ℕ} (h : 0 + (q + 1) = n + 1) (c₁ : SChain X R 0) (c₂ : SChain X R (q + 1)) :
    pairBdry X R (pairTensor X R h c₁ c₂) =
      pairTensor X R (by omega : 0 + q = n) c₁ (sBdry X R c₂) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, pairBdry_add, pairTensor_add_left, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, pairBdry_add, sBdry_add, pairTensor_add_right, hx, hy]
    · intro τ r₂
      rw [pairTensor_single, pairBdry_single, sBdry_single, pairTensor_smul_right, sBdryCell_eq]
      have hsum : ∀ (s : Finset (Fin (q + 2))) (f : Fin (q + 2) → SChain X R q),
          pairTensor X R (by omega : 0 + q = n) (Finsupp.single σ r₁) (∑ j ∈ s, f j) =
            ∑ j ∈ s, pairTensor X R (by omega : 0 + q = n) (Finsupp.single σ r₁) (f j) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, pairTensor_add_right, ih, Finset.sum_insert ha]
      rw [hsum]
      unfold pairBdryCell
      simp only [Nat.not_lt_zero, dite_false, zero_add, Nat.zero_le, dite_true, pow_zero, one_mul,
        Nat.sub_zero]
      rw [finset_smul_sum, finset_smul_sum]
      have hq : n = q := by omega
      subst hq
      apply Finset.sum_congr rfl
      intro j _
      rw [pairTensor_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        map_eqEmb_comp, face_map_eqEmb]
      congr 1
      ring

/-- Tensor boundary formula on `pairTensor` in degree `(p + 1, 0)`. -/
theorem pairBdry_pairTensor_succ_zero (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    {p n : ℕ} (h : (p + 1) + 0 = n + 1) (c₁ : SChain X R (p + 1)) (c₂ : SChain X R 0) :
    pairBdry X R (pairTensor X R h c₁ c₂) =
      pairTensor X R (by omega : p + 0 = n) (sBdry X R c₁) c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, pairBdry_add, sBdry_add, pairTensor_add_left, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, pairBdry_add, pairTensor_add_right, hx, hy]
    · intro τ r₂
      rw [pairTensor_single, pairBdry_single, sBdry_single, pairTensor_smul_left, sBdryCell_eq]
      have hsum : ∀ (s : Finset (Fin (p + 2))) (f : Fin (p + 2) → SChain X R p),
          pairTensor X R (by omega : p + 0 = n) (∑ i ∈ s, f i) (Finsupp.single τ r₂) =
            ∑ i ∈ s, pairTensor X R (by omega : p + 0 = n) (f i) (Finsupp.single τ r₂) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, pairTensor_add_left, ih, Finset.sum_insert ha]
      rw [hsum]
      unfold pairBdryCell
      have hnotle : ¬ (p + 1 ≤ n) := by omega
      simp only [Nat.succ_pos, dite_true, hnotle, dite_false, add_zero]
      rw [finset_smul_sum, finset_smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pairTensor_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        map_eqEmb_refl, map_eqEmb_comp]
      congr 1
      ring

/-- Tensor boundary formula on `pairTensor` in degree `(p + 1, q + 1)`. -/
theorem pairBdry_pairTensor_succ_succ (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    {p q n : ℕ} (h : (p + 1) + (q + 1) = n + 1)
    (c₁ : SChain X R (p + 1)) (c₂ : SChain X R (q + 1)) :
    pairBdry X R (pairTensor X R h c₁ c₂) =
      pairTensor X R (by omega : p + (q + 1) = n) (sBdry X R c₁) c₂ +
        (-1 : R) ^ (p + 1) • pairTensor X R (by omega : (p + 1) + q = n) c₁ (sBdry X R c₂) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, pairBdry_add, sBdry_add, pairTensor_add_left,
      pairTensor_add_left, smul_add, hx, hy]
    abel
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, pairBdry_add, pairTensor_add_right, sBdry_add,
        pairTensor_add_right, smul_add, hx, hy]
      abel
    · intro τ r₂
      rw [pairTensor_single, pairBdry_single, sBdry_single, sBdry_single, pairTensor_smul_left,
        pairTensor_smul_right, sBdryCell_eq, sBdryCell_eq]
      have hsumL : ∀ (s : Finset (Fin (p + 2))) (f : Fin (p + 2) → SChain X R p),
          pairTensor X R (by omega : p + (q + 1) = n) (∑ i ∈ s, f i) (Finsupp.single τ r₂) =
            ∑ i ∈ s, pairTensor X R (by omega : p + (q + 1) = n) (f i) (Finsupp.single τ r₂) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, pairTensor_add_left, ih, Finset.sum_insert ha]
      have hsumR : ∀ (s : Finset (Fin (q + 2))) (f : Fin (q + 2) → SChain X R q),
          pairTensor X R (by omega : (p + 1) + q = n) (Finsupp.single σ r₁) (∑ j ∈ s, f j) =
            ∑ j ∈ s, pairTensor X R (by omega : (p + 1) + q = n) (Finsupp.single σ r₁) (f j) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, pairTensor_add_right, ih, Finset.sum_insert ha]
      rw [hsumL, hsumR]
      unfold pairBdryCell
      have hle : p + 1 ≤ n := by omega
      simp only [Nat.succ_pos, dite_true, hle, smul_add]
      congr 1
      · rw [finset_smul_sum, finset_smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pairTensor_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
          map_eqEmb_refl, map_eqEmb_comp]
        congr 1; ring
      · rw [finset_smul_sum, finset_smul_sum, finset_smul_sum]
        refine Finset.sum_bij (fun j _ ↦ Fin.cast (by omega : n - (p + 1) + 2 = q + 2) j)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.cast_injective _ heq)
          (fun j _ ↦ ⟨Fin.cast (by omega) j, Finset.mem_univ _, by ext; simp⟩) ?_
        intro j _
        rw [pairTensor_single, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, map_eqEmb_comp, face_map_eqEmb]
        congr 1
        simp only [Fin.val_cast]
        ring

/-- Zero preservation of `evalPair`. -/
@[simp]
theorem evalPair_zero {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q) :
    evalPair hpq φ ψ 0 = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `evalPair`. -/
theorem evalPair_add {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q) (z₁ z₂ : PairChain X R n) :
    evalPair hpq φ ψ (z₁ + z₂) = evalPair hpq φ ψ z₁ + evalPair hpq φ ψ z₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
    (fun _ _ _ ↦ by split_ifs <;> simp [add_mul])

/-- Evaluation of `evalPair` on a single basis pair. -/
theorem evalPair_single {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q)
    (x : PairSimplex X n) (r : R) :
    evalPair hpq φ ψ (Finsupp.single x r) =
      if hx : x.1.val = p then
        r * (φ (X.map (eqEmb hx.symm) x.2.1) *
          ψ (X.map (eqEmb (by omega : q = n - x.1.val)) x.2.2))
      else 0 :=
  Finsupp.sum_single_index (by split_ifs <;> simp)

/-- Scalar linearity of `evalPair`. -/
theorem evalPair_smul {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q) (a : R) (z : PairChain X R n) :
    evalPair hpq φ ψ (a • z) = a * evalPair hpq φ ψ z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, evalPair_add, evalPair_add, h₁, h₂, mul_add]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, evalPair_single, evalPair_single]
    split_ifs <;> ring

/-- Subtraction linearity of `evalPair`. -/
theorem evalPair_sub {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q) (z₁ z₂ : PairChain X R n) :
    evalPair hpq φ ψ (z₁ - z₂) = evalPair hpq φ ψ z₁ - evalPair hpq φ ψ z₂ := by
  have hneg : evalPair hpq φ ψ (-z₂) = -evalPair hpq φ ψ z₂ := by
    simpa using evalPair_smul hpq φ ψ (-1 : R) z₂
  rw [sub_eq_add_neg, evalPair_add, hneg, ← sub_eq_add_neg]

/-- `evalPair` on `pairTensor` with matching bidegrees factors as a product. -/
theorem evalPair_pairTensor {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q)
    (c₁ : SChain X R p) (c₂ : SChain X R q) :
    evalPair hpq φ ψ (pairTensor X R hpq c₁ c₂) = evalSCochain φ c₁ * evalSCochain ψ c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, evalPair_add, evalSCochain_add, add_mul, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, evalPair_add, evalSCochain_add, mul_add, hx, hy]
    · intro τ r₂
      rw [pairTensor_single, evalPair_single, dite_eq_left rfl, map_eqEmb_refl, map_eqEmb_comp,
        map_eqEmb_refl, evalSCochain_single, evalSCochain_single]
      ring

/-- `evalPair` on `pairTensor` with mismatched bidegrees vanishes. -/
theorem evalPair_pairTensor_ne {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q p' q' n : ℕ}
    (hpq : p + q = n) (hpq' : p' + q' = n) (hne : p' ≠ p)
    (φ : SCochain X R p) (ψ : SCochain X R q)
    (c₁ : SChain X R p') (c₂ : SChain X R q') :
    evalPair hpq φ ψ (pairTensor X R hpq' c₁ c₂) = 0 := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, evalPair_add, hx, hy, add_zero]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, evalPair_add, hx, hy, add_zero]
    · intro τ r₂
      rw [pairTensor_single, evalPair_single, dite_eq_right hne]

/-- `evalPair` of `G`-invariant cochains is invariant under `pairAct`. -/
theorem evalPair_pairAct {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] {p q n : ℕ} (hpq : p + q = n) {aX : FreeGAction G X}
    {φ : SCochain X R p} {ψ : SCochain X R q}
    (hφ : IsGInvariantSCochain aX φ) (hψ : IsGInvariantSCochain aX ψ)
    (g : G) (z : PairChain X R n) :
    evalPair hpq φ ψ (pairAct aX g z) = evalPair hpq φ ψ z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [pairAct_add, evalPair_add, evalPair_add, h₁, h₂]
  · intro x r
    rw [pairAct_single, evalPair_single, evalPair_single]
    split_ifs with hx
    · dsimp only
      rw [← aX.act_map, ← aX.act_map, hφ, hψ]
    · rfl

/-- `evalPair` of two cocycles vanishes on every `pairBdry` boundary. -/
theorem evalPair_pairBdry_of_cocycles {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    {p q n : ℕ} (hpq : p + q = n) {φ : SCochain X R p} {ψ : SCochain X R q}
    (hφ : sCobdry φ = 0) (hψ : sCobdry ψ = 0) (z : PairChain X R (n + 1)) :
    evalPair hpq φ ψ (pairBdry X R z) = 0 := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [pairBdry_add, evalPair_add, h₁, h₂, add_zero]
  · intro x r
    rcases x with ⟨a, σ, τ⟩
    have hpt : Finsupp.single (⟨a, σ, τ⟩ : PairSimplex X (n + 1)) r =
        pairTensor X R (by omega : a.val + (n + 1 - a.val) = n + 1)
          (Finsupp.single σ r) (Finsupp.single τ 1) := by
      rw [pairTensor_single, map_eqEmb_refl, mul_one]
    rw [hpt]
    -- Use `pairBdry_pairTensor` by writing `a.val` and `n + 1 - a.val` as natural numbers.
    suffices hgen : ∀ (u v : ℕ) (huv : u + v = n + 1) (c₁ : SChain X R u) (c₂ : SChain X R v),
        evalPair hpq φ ψ (pairBdry X R (pairTensor X R huv c₁ c₂)) = 0 from
      hgen a.val (n + 1 - a.val) (by omega) (Finsupp.single σ r) (Finsupp.single τ 1)
    intro u v huv c₁ c₂
    cases u with
    | zero =>
      cases v with
      | zero => omega
      | succ v' =>
        rw [pairBdry_pairTensor_zero_succ]
        by_cases h0 : (0 : ℕ) = p
        · subst h0
          have hv : v' = q := by omega
          subst hv
          rw [evalPair_pairTensor, ← evalSCochain_sCobdry, hψ, evalSCochain_zero_cochain, mul_zero]
        · exact evalPair_pairTensor_ne hpq (by omega) h0 φ ψ c₁ (sBdry X R c₂)
    | succ u' =>
      cases v with
      | zero =>
        rw [pairBdry_pairTensor_succ_zero]
        by_cases hu : u' = p
        · subst hu
          have hq : 0 = q := by omega
          subst hq
          rw [evalPair_pairTensor, ← evalSCochain_sCobdry, hφ, evalSCochain_zero_cochain, zero_mul]
        · exact evalPair_pairTensor_ne hpq (by omega) hu φ ψ (sBdry X R c₁) c₂
      | succ v' =>
        rw [pairBdry_pairTensor_succ_succ, evalPair_add, evalPair_smul]
        have h1 : evalPair hpq φ ψ
            (pairTensor X R (by omega : u' + (v' + 1) = n) (sBdry X R c₁) c₂) = 0 := by
          by_cases hu : u' = p
          · subst hu
            have hv : v' + 1 = q := by omega
            subst hv
            rw [evalPair_pairTensor, ← evalSCochain_sCobdry, hφ, evalSCochain_zero_cochain,
              zero_mul]
          · exact evalPair_pairTensor_ne hpq (by omega) hu φ ψ (sBdry X R c₁) c₂
        have h2 : evalPair hpq φ ψ
            (pairTensor X R (by omega : (u' + 1) + v' = n) c₁ (sBdry X R c₂)) = 0 := by
          by_cases hu : u' + 1 = p
          · subst hu
            have hv : v' = q := by omega
            subst hv
            rw [evalPair_pairTensor, ← evalSCochain_sCobdry, hψ, evalSCochain_zero_cochain,
              mul_zero]
          · exact evalPair_pairTensor_ne hpq (by omega) hu φ ψ c₁ (sBdry X R c₂)
        rw [h1, h2, mul_zero, add_zero]

/-- Zero preservation of `awChain`. -/
@[simp]
theorem awChain_zero (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ} :
    awChain X R (0 : SChain X R n) = 0 := by
  change (0 : SChain X R n).sum _ = 0
  exact Finsupp.sum_zero_index

/-- Additivity of `awChain`. -/
theorem awChain_add (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (c₁ c₂ : SChain X R n) :
    awChain X R (c₁ + c₂) = awChain X R c₁ + awChain X R c₂ := by
  change (c₁ + c₂ : SChain X R n).sum _ = _
  exact Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ _ _ ↦ by rw [← Finset.sum_add_distrib]; simp [Finsupp.single_add])

/-- Action of `awChain` on a single basis chain. -/
theorem awChain_single (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (σ : X.Simplex n) (r : R) :
    awChain X R (Finsupp.single σ r) =
      ∑ a : Fin (n + 1),
        Finsupp.single
          ⟨a, X.map (frontEmb a.val (by omega)) σ,
            X.map (backEmb a.val (n - a.val) (by omega)) σ⟩ r := by
  change (Finsupp.single σ r : SChain X R n).sum _ = _
  exact Finsupp.sum_single_index (by simp)

/-- Scalar linearity of `awChain`. -/
theorem awChain_smul (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (a : R) (c : SChain X R n) :
    awChain X R (a • c) = a • awChain X R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, awChain_add X, awChain_add X, smul_add, h₁, h₂]
  · intro σ r
    rw [Finsupp.smul_single, smul_eq_mul, awChain_single X, awChain_single X, finset_smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finsupp.smul_single, smul_eq_mul]

/-- `awChain` preserves augmentation. -/
theorem pairAug_awChain (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    (c : SChain X R 0) :
    pairAug X R (awChain X R c) = sAug X R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [awChain_add X, pairAug_add, sAug_add, h₁, h₂]
  · intro v r
    rw [awChain_single X, Fin.sum_univ_one, pairAug_single, sAug_single]

/-- `awChain` is `G`-equivariant. -/
theorem pairAct_awChain {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {n : ℕ} (g : G) (c : SChain X R n) :
    pairAct aX g (awChain X R c) = awChain X R (actSChain aX g c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [awChain_add, pairAct_add, actSChain_add, awChain_add, h₁, h₂]
  · intro σ r
    rw [awChain_single, actSChain_single, awChain_single]
    have hsum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → PairChain X R n),
        pairAct aX g (∑ i ∈ s, f i) = ∑ i ∈ s, pairAct aX g (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, pairAct_add, ih, Finset.sum_insert ha]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [pairAct_single, aX.act_map, aX.act_map]

/-- Pairing `(φ, ψ)` with `awChain c` equals evaluating the cup product `sCup hpq φ ψ` on `c`. -/
theorem evalPair_awChain {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q n : ℕ}
    (hpq : p + q = n) (φ : SCochain X R p) (ψ : SCochain X R q) (c : SChain X R n) :
    evalPair hpq φ ψ (awChain X R c) = evalSCochain (sCup hpq φ ψ) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [awChain_add, evalPair_add, evalSCochain_add, h₁, h₂]
  · intro σ r
    rw [awChain_single, evalSCochain_single]
    have hsum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → PairChain X R n),
        evalPair hpq φ ψ (∑ a ∈ s, f a) = ∑ a ∈ s, evalPair hpq φ ψ (f a) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, evalPair_add, ih, Finset.sum_insert ha]
    rw [hsum, Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
    · rw [evalPair_single, dite_eq_left rfl, map_eqEmb_refl]
      have hback : (eqEmb (by omega : q = n - p)).trans (backEmb p (n - p) (by omega)) =
          backEmb p q hpq := by
        apply RelEmbedding.ext; intro j; apply Fin.ext; simp [eqEmb_apply, backEmb_apply]
      rw [← X.map_comp, hback]
      rfl
    · intro a _ hne
      rw [evalPair_single, dite_eq_right (fun heq ↦ hne (Fin.ext heq))]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem pairSimplex_eq_of_map {X : SemiSimplicialSet} {n q : ℕ}
    {a₁ a₂ : Fin (n + 1)} (ha : a₁ = a₂)
    (α₁ : Fin (a₁.val + 1) ↪o Fin (q + 1)) (α₂ : Fin (a₂.val + 1) ↪o Fin (q + 1))
    (β₁ : Fin (n - a₁.val + 1) ↪o Fin (q + 1)) (β₂ : Fin (n - a₂.val + 1) ↪o Fin (q + 1))
    (hα : ∀ i : Fin (a₁.val + 1), (α₁ i).val = (α₂ ⟨i.val, by rw [← ha]; exact i.isLt⟩).val)
    (hβ : ∀ j : Fin (n - a₁.val + 1),
      (β₁ j).val = (β₂ ⟨j.val, by rw [← ha]; exact j.isLt⟩).val)
    (σ : X.Simplex q) :
    (⟨a₁, X.map α₁ σ, X.map β₁ σ⟩ : PairSimplex X n) = ⟨a₂, X.map α₂ σ, X.map β₂ σ⟩ := by
  subst ha
  have h1 : α₁ = α₂ := RelEmbedding.ext fun i ↦ Fin.ext (hα i)
  have h2 : β₁ = β₂ := RelEmbedding.ext fun j ↦ Fin.ext (hβ j)
  rw [h1, h2]

/-- `awChain` is a chain map: `∂_⊗ ∘ AW = AW ∘ ∂`. -/
theorem pairBdry_awChain (X : SemiSimplicialSet) (R : Type*) [CommRing R] {n : ℕ}
    (c : SChain X R (n + 1)) :
    pairBdry X R (awChain X R c) = awChain X R (sBdry X R c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [awChain_add, pairBdry_add, sBdry_add, awChain_add, h₁, h₂]
  · intro σ r
    rw [awChain_single, sBdry_single, awChain_smul]
    have hsumB : ∀ (s : Finset (Fin (n + 2))) (f : Fin (n + 2) → PairChain X R (n + 1)),
        pairBdry X R (∑ a ∈ s, f a) = ∑ a ∈ s, pairBdry X R (f a) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, pairBdry_add, ih, Finset.sum_insert ha]
    rw [hsumB]
    have hsm : (∑ a : Fin (n + 2), pairBdry X R
        (Finsupp.single ⟨a, X.map (frontEmb a.val (by omega)) σ,
          X.map (backEmb a.val (n + 1 - a.val) (by omega)) σ⟩ r)) =
        r • ∑ a : Fin (n + 2), pairBdryCell X R
          ⟨a, X.map (frontEmb a.val (by omega)) σ,
            X.map (backEmb a.val (n + 1 - a.val) (by omega)) σ⟩ := by
      rw [finset_smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact pairBdry_single X R _ r
    rw [hsm]
    congr 1
    rw [sBdryCell_eq]
    have hsumA : ∀ (s : Finset (Fin (n + 2))) (f : Fin (n + 2) → SChain X R n),
        awChain X R (∑ k ∈ s, f k) = ∑ k ∈ s, awChain X R (f k) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, awChain_add, ih, Finset.sum_insert ha]
    rw [hsumA]
    simp_rw [awChain_single]
    rw [Finset.sum_comm]
    unfold pairBdryCell
    rw [Finset.sum_add_distrib]
    have hL : (∑ a : Fin (n + 2), if ha : 0 < a.val then
        ∑ i : Fin (a.val - 1 + 2),
          Finsupp.single
            (⟨⟨a.val - 1, by omega⟩,
              X.face i (X.map (eqEmb (by dsimp; omega)) (X.map (frontEmb a.val (by omega)) σ)),
              X.map (eqEmb (by dsimp; omega))
                (X.map (backEmb a.val (n + 1 - a.val) (by omega)) σ)⟩ : PairSimplex X n)
            ((-1 : R) ^ i.val)
        else 0) =
        ∑ a : Fin (n + 1),
          ((∑ i : Fin (a.val + 1),
            Finsupp.single
              (⟨a, X.map (frontEmb a.val (by omega)) (X.face (⟨i.val, by omega⟩ : Fin (n + 2)) σ),
                X.map (backEmb a.val (n - a.val) (by omega))
                  (X.face (⟨i.val, by omega⟩ : Fin (n + 2)) σ)⟩ : PairSimplex X n)
              ((-1 : R) ^ i.val)) +
          Finsupp.single
            (⟨a, X.map (frontEmb a.val (by omega)) σ,
              X.map (backEmb (a.val + 1) (n - a.val) (by omega)) σ⟩ : PairSimplex X n)
            ((-1 : R) ^ (a.val + 1))) := by
      rw [Fin.sum_univ_succ, dite_eq_right (by simp), zero_add]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Fin.val_succ, Nat.succ_pos, dite_true]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        congr 1
        simp only [SemiSimplicialSet.face_eq_map, ← X.map_comp]
        refine pairSimplex_eq_of_map (by ext; simp) _ _ _ _ ?_ ?_ σ
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
            frontEmb_apply, eqEmb_apply, Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, frontEmb_apply] at * <;> omega
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
            backEmb_apply, eqEmb_apply, Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, backEmb_apply] at * <;> omega
      · congr 1
        simp only [SemiSimplicialSet.face_eq_map, ← X.map_comp]
        refine pairSimplex_eq_of_map (by ext; simp) _ _ _ _ ?_ ?_ σ
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
            frontEmb_apply, eqEmb_apply, Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *
          omega
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, backEmb_apply, eqEmb_apply]
    have hR : (∑ a : Fin (n + 2), if hb : a.val ≤ n then
        ∑ j : Fin (n - a.val + 2),
          Finsupp.single
            (⟨⟨a.val, by omega⟩,
              X.map (frontEmb a.val (by omega)) σ,
              X.face j (X.map (eqEmb (by dsimp; omega))
                (X.map (backEmb a.val (n + 1 - a.val) (by omega)) σ))⟩ : PairSimplex X n)
            ((-1 : R) ^ a.val * (-1 : R) ^ j.val)
        else 0) =
        ∑ a : Fin (n + 1),
          (Finsupp.single
            (⟨a, X.map (frontEmb a.val (by omega)) σ,
              X.map (backEmb (a.val + 1) (n - a.val) (by omega)) σ⟩ : PairSimplex X n)
            ((-1 : R) ^ a.val) +
          ∑ j : Fin (n - a.val + 1),
            Finsupp.single
              (⟨a,
                X.map (frontEmb a.val (by omega))
                  (X.face (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2)) σ),
                X.map (backEmb a.val (n - a.val) (by omega))
                  (X.face (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2)) σ)⟩ : PairSimplex X n)
              ((-1 : R) ^ (a.val + j.val + 1))) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (n + 1)).val ≤ n) := by simp
      rw [dite_eq_right hlast, add_zero]
      apply Finset.sum_congr rfl
      intro a _
      have ha : a.castSucc.val ≤ n := by simp; omega
      rw [dite_eq_left ha]
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_castSucc, Fin.val_zero, pow_zero, mul_one]
        congr 1
        simp only [SemiSimplicialSet.face_eq_map, ← X.map_comp]
        refine pairSimplex_eq_of_map (by ext; simp) _ _ _ _ ?_ ?_ σ
        · intro k; simp [frontEmb_apply]
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
            backEmb_apply, eqEmb_apply, Fin.succAbove_zero, Fin.val_succ]
          omega
      · apply Finset.sum_congr rfl
        intro j _
        have hsgn : (-1 : R) ^ a.castSucc.val * (-1 : R) ^ j.succ.val =
            (-1 : R) ^ (a.val + j.val + 1) := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          rw [← pow_add]
          congr 1
        rw [hsgn]
        congr 1
        simp only [SemiSimplicialSet.face_eq_map, ← X.map_comp]
        refine pairSimplex_eq_of_map (by ext; simp) _ _ _ _ ?_ ?_ σ
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
            frontEmb_apply, Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, frontEmb_apply] at *
          omega
        · intro k
          simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
            backEmb_apply, eqEmb_apply, Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, backEmb_apply] at * <;> omega
    rw [hL, hR, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hmid :
        Finsupp.single
          (⟨a, X.map (frontEmb a.val (by omega)) σ,
            X.map (backEmb (a.val + 1) (n - a.val) (by omega)) σ⟩ : PairSimplex X n)
          ((-1 : R) ^ (a.val + 1)) +
        Finsupp.single
          (⟨a, X.map (frontEmb a.val (by omega)) σ,
            X.map (backEmb (a.val + 1) (n - a.val) (by omega)) σ⟩ : PairSimplex X n)
          ((-1 : R) ^ a.val) = 0 := by
      rw [← Finsupp.single_add, pow_succ]
      have h0 : (-1 : R) ^ a.val * (-1 : R) + (-1 : R) ^ a.val = 0 := by ring
      rw [h0, Finsupp.single_zero]
    have hcomb :
        ((∑ i : Fin (a.val + 1),
          Finsupp.single
            (⟨a, X.map (frontEmb a.val (by omega)) (X.face (⟨i.val, by omega⟩ : Fin (n + 2)) σ),
              X.map (backEmb a.val (n - a.val) (by omega))
                (X.face (⟨i.val, by omega⟩ : Fin (n + 2)) σ)⟩ : PairSimplex X n)
            ((-1 : R) ^ i.val)) +
        Finsupp.single
          (⟨a, X.map (frontEmb a.val (by omega)) σ,
            X.map (backEmb (a.val + 1) (n - a.val) (by omega)) σ⟩ : PairSimplex X n)
          ((-1 : R) ^ (a.val + 1))) +
        (Finsupp.single
          (⟨a, X.map (frontEmb a.val (by omega)) σ,
            X.map (backEmb (a.val + 1) (n - a.val) (by omega)) σ⟩ : PairSimplex X n)
          ((-1 : R) ^ a.val) +
        ∑ j : Fin (n - a.val + 1),
          Finsupp.single
            (⟨a,
              X.map (frontEmb a.val (by omega))
                (X.face (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2)) σ),
              X.map (backEmb a.val (n - a.val) (by omega))
                (X.face (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2)) σ)⟩ : PairSimplex X n)
            ((-1 : R) ^ (a.val + j.val + 1))) =
        (∑ i : Fin (a.val + 1),
          Finsupp.single
            (⟨a, X.map (frontEmb a.val (by omega)) (X.face (⟨i.val, by omega⟩ : Fin (n + 2)) σ),
              X.map (backEmb a.val (n - a.val) (by omega))
                (X.face (⟨i.val, by omega⟩ : Fin (n + 2)) σ)⟩ : PairSimplex X n)
            ((-1 : R) ^ i.val)) +
        (∑ j : Fin (n - a.val + 1),
          Finsupp.single
            (⟨a,
              X.map (frontEmb a.val (by omega))
                (X.face (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2)) σ),
              X.map (backEmb a.val (n - a.val) (by omega))
                (X.face (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2)) σ)⟩ : PairSimplex X n)
            ((-1 : R) ^ (a.val + j.val + 1))) := by
      calc _ = (∑ i : Fin (a.val + 1), _) +
            (Finsupp.single _ ((-1 : R) ^ (a.val + 1)) + Finsupp.single _ ((-1 : R) ^ a.val)) +
            (∑ j : Fin (n - a.val + 1), _) := by abel
        _ = _ := by rw [hmid, add_zero]
    rw [hcomb]
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 2) ↦ k.val ≤ a.val)]
    congr 1
    · refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin (n + 2))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk
        have hle : k.val ≤ a.val := (Finset.mem_filter.mp hk).2
        exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · refine Finset.sum_bij (fun j _ ↦ (⟨a.val + j.val + 1, by omega⟩ : Fin (n + 2))) ?_ ?_ ?_
        (fun _ _ ↦ rfl)
      · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro _ _ _ _ h
        have hv := congrArg Fin.val h
        exact Fin.ext (by dsimp at hv; omega)
      · intro k hk
        have hgt : ¬ k.val ≤ a.val := (Finset.mem_filter.mp hk).2
        refine ⟨⟨k.val - a.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp; omega

/-- Explicit contracting homotopy on `PairChain (barSimplicialSet G) R n`. -/
noncomputable def pairContract (G : Type) [Zero G] (R : Type*) [CommRing R] {n : ℕ}
    (z : PairChain (barSimplicialSet G) R n) :
    PairChain (barSimplicialSet G) R (n + 1) :=
  z.sum fun x r ↦
    pairTensor (barSimplicialSet G) R (by omega : (x.1.val + 1) + (n - x.1.val) = n + 1)
      (barContract G R (Finsupp.single x.2.1 r)) (Finsupp.single x.2.2 1) +
    if hx : x.1.val = 0 then
      pairTensor (barSimplicialSet G) R (by omega : 0 + (n - x.1.val + 1) = n + 1)
        (Finsupp.single (barZeroVertex G) r) (barContract G R (Finsupp.single x.2.2 1))
    else 0

/-- Zero preservation of `pairContract`. -/
@[simp]
theorem pairContract_zero (G : Type) [Zero G] (R : Type*) [CommRing R] {n : ℕ} :
    pairContract G R (0 : PairChain (barSimplicialSet G) R n) = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `pairContract`. -/
theorem pairContract_add (G : Type) [Zero G] (R : Type*) [CommRing R] {n : ℕ}
    (z₁ z₂ : PairChain (barSimplicialSet G) R n) :
    pairContract G R (z₁ + z₂) = pairContract G R z₁ + pairContract G R z₂ := by
  refine Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp) (fun x a b ↦ ?_)
  rw [Finsupp.single_add, barContract_add, pairTensor_add_left]
  split_ifs
  · rw [Finsupp.single_add, pairTensor_add_left]
    abel
  · simp

/-- Action of `pairContract` on a single basis pair. -/
theorem pairContract_single (G : Type) [Zero G] (R : Type*) [CommRing R] {n : ℕ}
    (x : PairSimplex (barSimplicialSet G) n) (r : R) :
    pairContract G R (Finsupp.single x r) =
      pairTensor (barSimplicialSet G) R (by omega : (x.1.val + 1) + (n - x.1.val) = n + 1)
        (barContract G R (Finsupp.single x.2.1 r)) (Finsupp.single x.2.2 1) +
      if hx : x.1.val = 0 then
        pairTensor (barSimplicialSet G) R (by omega : 0 + (n - x.1.val + 1) = n + 1)
          (Finsupp.single (barZeroVertex G) r) (barContract G R (Finsupp.single x.2.2 1))
      else 0 :=
  Finsupp.sum_single_index (by split_ifs <;> simp)

/-- Scalar linearity of `pairContract`. -/
theorem pairContract_smul (G : Type) [Zero G] (R : Type*) [CommRing R] {n : ℕ}
    (a : R) (z : PairChain (barSimplicialSet G) R n) :
    pairContract G R (a • z) = a • pairContract G R z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, pairContract_add, pairContract_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, pairContract_single, pairContract_single, smul_add]
    congr 1
    · rw [show Finsupp.single x.2.1 (a * r) = a • Finsupp.single x.2.1 r by
        rw [Finsupp.smul_single, smul_eq_mul], barContract_smul, pairTensor_smul_left]
    · split_ifs
      · rw [show Finsupp.single (barZeroVertex G) (a * r) =
          a • Finsupp.single (barZeroVertex G) r by rw [Finsupp.smul_single, smul_eq_mul],
          pairTensor_smul_left]
      · simp

/-- Formula for `pairContract` on `pairTensor` at degree `(0, n)`. -/
private theorem pairContract_pairTensor_zero (G : Type) [Zero G] (R : Type*) [CommRing R]
    {n : ℕ} (c₁ : SChain (barSimplicialSet G) R 0) (c₂ : SChain (barSimplicialSet G) R n) :
    pairContract G R (pairTensor (barSimplicialSet G) R (zero_add n) c₁ c₂) =
      pairTensor (barSimplicialSet G) R (by omega : 1 + n = n + 1) (barContract G R c₁) c₂ +
      sAug (barSimplicialSet G) R c₁ •
        pairTensor (barSimplicialSet G) R (zero_add (n + 1))
          (Finsupp.single (barZeroVertex G) 1) (barContract G R c₂) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, pairContract_add, barContract_add, pairTensor_add_left,
      sAug_add, add_smul, hx, hy]
    abel
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, pairContract_add, pairTensor_add_right, barContract_add,
        pairTensor_add_right, smul_add, hx, hy]
      abel
    · intro τ r₂
      rw [pairTensor_single, pairContract_single, dite_eq_left rfl, sAug_single]
      congr 1
      · rw [barContract_single, barContract_single, pairTensor_single, pairTensor_single]
        simp only [map_eqEmb_refl, mul_one]
      · rw [barContract_single, barContract_single, pairTensor_single, pairTensor_single,
          Finsupp.smul_single, smul_eq_mul]
        simp only [map_eqEmb_refl, mul_one, one_mul]

/-- Formula for `pairContract` on `pairTensor` at degree `(p + 1, q)`. -/
private theorem pairContract_pairTensor_succ (G : Type) [Zero G] (R : Type*) [CommRing R]
    {p q n : ℕ} (h : (p + 1) + q = n)
    (c₁ : SChain (barSimplicialSet G) R (p + 1)) (c₂ : SChain (barSimplicialSet G) R q) :
    pairContract G R (pairTensor (barSimplicialSet G) R h c₁ c₂) =
      pairTensor (barSimplicialSet G) R (by omega : (p + 2) + q = n + 1)
        (barContract G R c₁) c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [pairTensor_add_left, pairContract_add, barContract_add, pairTensor_add_left, hx, hy]
  · intro σ r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [pairTensor_add_right, pairContract_add, pairTensor_add_right, hx, hy]
    · intro τ r₂
      rw [pairTensor_single, pairContract_single, dite_eq_right (Nat.succ_ne_zero p), add_zero,
        barContract_single, barContract_single, pairTensor_single, pairTensor_single,
        map_eqEmb_comp]
      simp only [mul_one]

/-- Contracting homotopy identity at degree `0` on `PairChain (barSimplicialSet G) R 0`. -/
theorem pairBdry_pairContract_zero (G : Type) [Zero G] (R : Type*) [CommRing R]
    (z : PairChain (barSimplicialSet G) R 0) :
    pairBdry (barSimplicialSet G) R (pairContract G R z) =
      z - pairAug (barSimplicialSet G) R z •
        Finsupp.single ⟨0, barZeroVertex G, barZeroVertex G⟩ 1 := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [pairContract_add, pairBdry_add, pairAug_add, add_smul, h₁, h₂]
    abel
  · intro x r
    rcases x with ⟨a, σ, τ⟩
    have ha : a = 0 := Fin.eq_zero a
    subst ha
    suffices h0 : ∀ (u v : (barSimplicialSet G).Simplex 0),
        pairBdry (barSimplicialSet G) R
          (pairContract G R
            (Finsupp.single (⟨0, u, v⟩ : PairSimplex (barSimplicialSet G) 0) r)) =
        Finsupp.single (⟨0, u, v⟩ : PairSimplex (barSimplicialSet G) 0) r -
          pairAug (barSimplicialSet G) R
            (Finsupp.single (⟨0, u, v⟩ : PairSimplex (barSimplicialSet G) 0) r) •
            Finsupp.single ⟨0, barZeroVertex G, barZeroVertex G⟩ 1 from
      h0 σ τ
    intro u v
    have hpt : Finsupp.single (⟨0, u, v⟩ : PairSimplex (barSimplicialSet G) 0) r =
        pairTensor (barSimplicialSet G) R (zero_add 0)
          (Finsupp.single u r) (Finsupp.single v 1) := by
      rw [pairTensor_single, map_eqEmb_refl, mul_one]
      rfl
    rw [hpt, pairContract_pairTensor_zero, pairBdry_add, pairBdry_pairTensor_succ_zero,
      pairBdry_smul, pairBdry_pairTensor_zero_succ, sBdry_barContract_zero, sBdry_barContract_zero,
      sAug_single, sAug_single]
    rw [← hpt, pairAug_single]
    have hsub1 : pairTensor (barSimplicialSet G) R (zero_add 0)
        (Finsupp.single u r - r • Finsupp.single (barZeroVertex G) 1) (Finsupp.single v 1) =
        pairTensor (barSimplicialSet G) R (zero_add 0) (Finsupp.single u r) (Finsupp.single v 1) -
        r • pairTensor (barSimplicialSet G) R (zero_add 0)
          (Finsupp.single (barZeroVertex G) 1) (Finsupp.single v 1) := by
      rw [sub_eq_add_neg, pairTensor_add_left, ← neg_one_smul R, pairTensor_smul_left,
        pairTensor_smul_left]
      simp [sub_eq_add_neg]
    have hsub2 : pairTensor (barSimplicialSet G) R (zero_add 0)
        (Finsupp.single (barZeroVertex G) 1)
        (Finsupp.single v 1 - (1 : R) • Finsupp.single (barZeroVertex G) 1) =
        pairTensor (barSimplicialSet G) R (zero_add 0)
          (Finsupp.single (barZeroVertex G) 1) (Finsupp.single v 1) -
        pairTensor (barSimplicialSet G) R (zero_add 0)
          (Finsupp.single (barZeroVertex G) 1) (Finsupp.single (barZeroVertex G) 1) := by
      rw [one_smul, sub_eq_add_neg, pairTensor_add_right, ← neg_one_smul R, pairTensor_smul_right]
      simp [sub_eq_add_neg]
    rw [hsub1, hsub2, smul_sub, ← hpt]
    have h00 : pairTensor (barSimplicialSet G) R (zero_add 0)
        (Finsupp.single (barZeroVertex G) (1 : R)) (Finsupp.single (barZeroVertex G) (1 : R)) =
        Finsupp.single (⟨0, barZeroVertex G, barZeroVertex G⟩ :
          PairSimplex (barSimplicialSet G) 0) 1 := by
      rw [pairTensor_single, map_eqEmb_refl, mul_one]
      rfl
    rw [h00]
    abel

/-- Contracting homotopy identity on `pairTensor` in total degree `n + 1`. -/
private theorem pairBdry_pairContract_pairTensor (G : Type) [Zero G] (R : Type*) [CommRing R]
    {p q n : ℕ} (hpq : p + q = n + 1)
    (c₁ : SChain (barSimplicialSet G) R p) (c₂ : SChain (barSimplicialSet G) R q) :
    pairBdry (barSimplicialSet G) R
        (pairContract G R (pairTensor (barSimplicialSet G) R hpq c₁ c₂)) +
      pairContract G R
        (pairBdry (barSimplicialSet G) R (pairTensor (barSimplicialSet G) R hpq c₁ c₂)) =
      pairTensor (barSimplicialSet G) R hpq c₁ c₂ := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      have hq : q' = n := by omega
      subst hq
      rw [pairContract_pairTensor_zero, pairBdry_add, pairBdry_pairTensor_succ_succ,
        pairBdry_smul, pairBdry_pairTensor_zero_succ, pairBdry_pairTensor_zero_succ,
        pairContract_pairTensor_zero, sBdry_barContract_zero]
      have hsub : pairTensor (barSimplicialSet G) R (zero_add (q' + 1))
          (c₁ - sAug (barSimplicialSet G) R c₁ • Finsupp.single (barZeroVertex G) 1) c₂ =
          pairTensor (barSimplicialSet G) R (zero_add (q' + 1)) c₁ c₂ -
          sAug (barSimplicialSet G) R c₁ • pairTensor (barSimplicialSet G) R (zero_add (q' + 1))
            (Finsupp.single (barZeroVertex G) 1) c₂ := by
        rw [sub_eq_add_neg, pairTensor_add_left, ← neg_one_smul R, pairTensor_smul_left,
          pairTensor_smul_left]
        simp [sub_eq_add_neg]
      rw [hsub, pow_one, neg_one_smul]
      have hcomb :
          sAug (barSimplicialSet G) R c₁ •
              pairTensor (barSimplicialSet G) R (zero_add (q' + 1))
                (Finsupp.single (barZeroVertex G) 1)
                (sBdry (barSimplicialSet G) R (barContract G R c₂)) +
          sAug (barSimplicialSet G) R c₁ •
              pairTensor (barSimplicialSet G) R (zero_add (q' + 1))
                (Finsupp.single (barZeroVertex G) 1)
                (barContract G R (sBdry (barSimplicialSet G) R c₂)) =
          sAug (barSimplicialSet G) R c₁ •
              pairTensor (barSimplicialSet G) R (zero_add (q' + 1))
                (Finsupp.single (barZeroVertex G) 1) c₂ := by
        rw [← smul_add, ← pairTensor_add_right, sBdry_barContract_succ]
      have hcancel :
          -(pairTensor (barSimplicialSet G) R (by omega : 1 + q' = q' + 1)
              (barContract G R c₁) (sBdry (barSimplicialSet G) R c₂)) +
          pairTensor (barSimplicialSet G) R (by omega : 1 + q' = q' + 1)
              (barContract G R c₁) (sBdry (barSimplicialSet G) R c₂) = 0 := neg_add_cancel _
      calc (pairTensor _ R _ c₁ c₂ -
              sAug _ R c₁ • pairTensor _ R _ (Finsupp.single (barZeroVertex G) 1) c₂ +
            -(pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂)) +
            sAug _ R c₁ • pairTensor _ R _ (Finsupp.single (barZeroVertex G) 1)
              (sBdry _ R (barContract G R c₂))) +
          (pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂) +
            sAug _ R c₁ • pairTensor _ R _ (Finsupp.single (barZeroVertex G) 1)
              (barContract G R (sBdry _ R c₂)))
          = pairTensor _ R _ c₁ c₂ -
              sAug _ R c₁ • pairTensor _ R _ (Finsupp.single (barZeroVertex G) 1) c₂ +
            (-(pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂)) +
              pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂)) +
            (sAug _ R c₁ • pairTensor _ R _ (Finsupp.single (barZeroVertex G) 1)
                (sBdry _ R (barContract G R c₂)) +
              sAug _ R c₁ • pairTensor _ R _ (Finsupp.single (barZeroVertex G) 1)
                (barContract G R (sBdry _ R c₂))) := by abel
        _ = pairTensor _ R _ c₁ c₂ := by rw [hcancel, hcomb, add_zero, sub_add_cancel]
  | succ p' =>
    cases q with
    | zero =>
      rw [pairContract_pairTensor_succ G R (p := p') (q := 0) (n := n + 1) hpq,
        pairBdry_pairTensor_succ_zero, pairBdry_pairTensor_succ_zero]
      cases p' with
      | zero =>
        have hn : n = 0 := by omega
        subst hn
        rw [pairContract_pairTensor_zero, sAug_sBdry, zero_smul]
        simp only [add_zero]
        rw [← pairTensor_add_left, sBdry_barContract_succ]
      | succ p'' =>
        rw [pairContract_pairTensor_succ G R (p := p'') (q := 0) (n := n) (by omega),
          ← pairTensor_add_left, sBdry_barContract_succ]
    | succ q' =>
      rw [pairContract_pairTensor_succ G R (p := p') (q := q' + 1) (n := n + 1) hpq,
        pairBdry_pairTensor_succ_succ, pairBdry_pairTensor_succ_succ,
        pairContract_add, pairContract_smul,
        pairContract_pairTensor_succ G R (p := p') (q := q') (n := n) (by omega)]
      have hpc : pairContract G R
          (pairTensor (barSimplicialSet G) R (by omega : p' + (q' + 1) = n)
            (sBdry (barSimplicialSet G) R c₁) c₂) =
          pairTensor (barSimplicialSet G) R hpq
            (barContract G R (sBdry (barSimplicialSet G) R c₁)) c₂ := by
        cases p' with
        | zero =>
          have hqn : q' + 1 = n := by omega
          subst hqn
          rw [pairContract_pairTensor_zero, sAug_sBdry, zero_smul, add_zero]
        | succ p'' =>
          rw [pairContract_pairTensor_succ G R (p := p'') (q := q' + 1) (n := n) (by omega)]
      rw [hpc]
      have hsgn : (-1 : R) ^ (p' + 2) + (-1 : R) ^ (p' + 1) = 0 := by
        rw [pow_succ]; ring
      have hcancel :
          (-1 : R) ^ (p' + 2) •
            pairTensor (barSimplicialSet G) R (by omega : (p' + 2) + q' = n + 1)
              (barContract G R c₁) (sBdry (barSimplicialSet G) R c₂) +
          (-1 : R) ^ (p' + 1) •
            pairTensor (barSimplicialSet G) R (by omega : (p' + 2) + q' = n + 1)
              (barContract G R c₁) (sBdry (barSimplicialSet G) R c₂) = 0 := by
        rw [← add_smul, hsgn, zero_smul]
      calc (pairTensor _ R hpq (sBdry _ R (barContract G R c₁)) c₂ +
            (-1 : R) ^ (p' + 2) • pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂)) +
          (pairTensor _ R hpq (barContract G R (sBdry _ R c₁)) c₂ +
            (-1 : R) ^ (p' + 1) • pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂))
          = (pairTensor _ R hpq (sBdry _ R (barContract G R c₁)) c₂ +
              pairTensor _ R hpq (barContract G R (sBdry _ R c₁)) c₂) +
            ((-1 : R) ^ (p' + 2) • pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂) +
              (-1 : R) ^ (p' + 1) • pairTensor _ R _ (barContract G R c₁) (sBdry _ R c₂)) := by
              abel
        _ = pairTensor _ R hpq c₁ c₂ := by
            rw [← pairTensor_add_left, sBdry_barContract_succ, hcancel, add_zero]

/-- Contracting homotopy at degree `n + 1` on `PairChain (barSimplicialSet G) R (n + 1)`. -/
theorem pairBdry_pairContract_succ (G : Type) [Zero G] (R : Type*) [CommRing R] {n : ℕ}
    (z : PairChain (barSimplicialSet G) R (n + 1)) :
    pairBdry (barSimplicialSet G) R (pairContract G R z) +
      pairContract G R (pairBdry (barSimplicialSet G) R z) = z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [pairContract_add, pairBdry_add, pairBdry_add, pairContract_add]
    calc (pairBdry _ R (pairContract G R c₁) + pairBdry _ R (pairContract G R c₂)) +
          (pairContract G R (pairBdry _ R c₁) + pairContract G R (pairBdry _ R c₂))
        = (pairBdry _ R (pairContract G R c₁) + pairContract G R (pairBdry _ R c₁)) +
          (pairBdry _ R (pairContract G R c₂) + pairContract G R (pairBdry _ R c₂)) := by abel
      _ = c₁ + c₂ := by rw [h₁, h₂]
  · intro x r
    rcases x with ⟨a, σ, τ⟩
    have hpt : Finsupp.single (⟨a, σ, τ⟩ : PairSimplex (barSimplicialSet G) (n + 1)) r =
        pairTensor (barSimplicialSet G) R (by omega : a.val + (n + 1 - a.val) = n + 1)
          (Finsupp.single σ r) (Finsupp.single τ 1) := by
      rw [pairTensor_single, map_eqEmb_refl, mul_one]
    rw [hpt]
    exact pairBdry_pairContract_pairTensor G R (by omega) (Finsupp.single σ r) (Finsupp.single τ 1)

end Papers.arxiv_2509_16802
