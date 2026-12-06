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

public import Papers.arxiv_2509_16802.ElemAbResolution
public import Papers.arxiv_2509_16802.PairChain

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group Cohomology Obstructions for Elementary Abelian `p`-Groups

Connects the explicit free resolution `elemAbRes p ν` with the bar complex `barSimplicialSet G`
and any exact free `G`-semi-simplicial set `(X, aX)`, proving the cohomological non-vanishing
obstructions needed for Volovikov's theorem:

- `phiGen` and `pairPhiC`: canonical `G`-equivariant chain lifts `P_*(G) → C_*(EG)` and
  `(P_* ⊗ P_*) → C_*(EG) ⊗ C_*(EG)`, with the Alexander–Whitney comparison homotopy
  `awHomotopyGen` yielding `evalSCochain_sCup_phiGen`.
- `EquivChainMap` and `ChainLift`: lifting `P_*(G)` into any exact free `G`-complex `(X, aX)`
  and comparing compositions to `EG` via `barHomotopyGen`.
- `not_coboundary_pullback_sCupPow_two` and `not_coboundary_pullback_sCupPow_odd`: non-triviality
  of pulled-back cup products of nonzero linear (`barCocycleOne`) and Bockstein
  (`barBocksteinTwo`) classes, proved via multiplicative `MvPolynomial (Fin ν) (ZMod p)`
  invariants.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Free-Module Extensions into `SChain` and `PairChain` -/

/-- `G`-equivariant linear extension of `f : Basis n → SChain X R m` to `(G × Basis n) →₀ R`. -/
noncomputable def extendSChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (c : (G × Basis n) →₀ R) : SChain X R m :=
  c.sum fun x r ↦ r • actSChain aX x.1 (f x.2)

/-- `G`-equivariant linear extension of `f : Basis n → PairChain X R m` to
`(G × Basis n) →₀ R`. -/
noncomputable def extendPairChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R m) (c : (G × Basis n) →₀ R) : PairChain X R m :=
  c.sum fun x r ↦ r • pairAct aX x.1 (f x.2)

@[simp]
private theorem extendSChain_zero {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) :
    extendSChain aX f 0 = 0 :=
  Finsupp.sum_zero_index

private theorem extendSChain_add {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (c₁ c₂ : (G × Basis n) →₀ R) :
    extendSChain aX f (c₁ + c₂) = extendSChain aX f c₁ + extendSChain aX f c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem extendSChain_single {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (g : G) (b : Basis n) (r : R) :
    extendSChain aX f (Finsupp.single (g, b) r) = r • actSChain aX g (f b) :=
  Finsupp.sum_single_index (zero_smul R _)

private theorem extendSChain_smul {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (a : R) (c : (G × Basis n) →₀ R) :
    extendSChain aX f (a • c) = a • extendSChain aX f c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, extendSChain_add, extendSChain_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, extendSChain_single, extendSChain_single, mul_smul]

private theorem extendSChain_sub {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (c₁ c₂ : (G × Basis n) →₀ R) :
    extendSChain aX f (c₁ - c₂) = extendSChain aX f c₁ - extendSChain aX f c₂ := by
  have hneg : extendSChain aX f (-c₂) = -extendSChain aX f c₂ := by
    simpa using extendSChain_smul aX f (-1 : R) c₂
  rw [sub_eq_add_neg, extendSChain_add, hneg, ← sub_eq_add_neg]

private theorem extendSChain_freeAct {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (g : G) (c : (G × Basis n) →₀ R) :
    extendSChain aX f (freeAct g c) = actSChain aX g (extendSChain aX f c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [freeAct_add, extendSChain_add, extendSChain_add, actSChain_add, h₁, h₂]
  · intro x r
    rw [freeAct_single, extendSChain_single, extendSChain_single, actSChain_smul,
      actSChain_actSChain]

private theorem extendSChain_freeExtend {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m k : ℕ}
    (f : Basis m → SChain X R k) (g : Basis n → (G × Basis m) →₀ R)
    (c : (G × Basis n) →₀ R) :
    extendSChain aX f (freeExtend g c) =
      extendSChain aX (fun b ↦ extendSChain aX f (g b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [freeExtend_add, extendSChain_add, extendSChain_add, h₁, h₂]
  · intro x r
    rw [freeExtend_single, extendSChain_smul, extendSChain_freeAct, extendSChain_single]

private theorem sAug_extendSChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n : ℕ}
    (f : Basis n → SChain X R 0) (c : (G × Basis n) →₀ R) :
    sAug X R (extendSChain aX f c) = c.sum fun x r ↦ r * sAug X R (f x.2) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, sAug_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  · intro x r
    rw [extendSChain_single, sAug_smul, sAug_actSChain, Finsupp.sum_single_index (zero_mul _)]

private theorem sBdry_extendSChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R (m + 1)) (c : (G × Basis n) →₀ R) :
    sBdry X R (extendSChain aX f c) = extendSChain aX (fun b ↦ sBdry X R (f b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, sBdry_add, extendSChain_add, h₁, h₂]
  · intro x r
    rw [extendSChain_single, sBdry_smul, ← actSChain_sBdry, extendSChain_single]

private theorem evalSCochain_extendSChain_of_inv {G : Type} [AddCommGroup G]
    {X : SemiSimplicialSet} {R : Type} [CommRing R] {Basis : ℕ → Type} {aX : FreeGAction G X}
    {n m : ℕ} {φ : SCochain X R m} (hφ : IsGInvariantSCochain aX φ)
    (f : Basis n → SChain X R m) (c : (G × Basis n) →₀ R) :
    evalSCochain φ (extendSChain aX f c) =
      c.sum fun x r ↦ r * evalSCochain φ (f x.2) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, evalSCochain_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  · intro x r
    rw [extendSChain_single, evalSCochain_smul, evalSCochain_actSChain hφ,
      Finsupp.sum_single_index (zero_mul _)]

private theorem evalSCochain_extendSChain_bdryGen_eq_zero {G : Type} [AddCommGroup G]
    {X : SemiSimplicialSet} {R : Type} [CommRing R] (C : FreeGComplex G R)
    {aX : FreeGAction G X} {n m : ℕ} {φ : SCochain X R m} (hφ : IsGInvariantSCochain aX φ)
    (f : C.Basis n → SChain X R m) (b : C.Basis (n + 1)) :
    evalSCochain φ (extendSChain aX f (C.bdryGen b)) = 0 := by
  rw [evalSCochain_extendSChain_of_inv hφ]
  exact C.bdry_inAugIdeal b (fun b' ↦ evalSCochain φ (f b'))

@[simp]
private theorem extendPairChain_zero {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R m) :
    extendPairChain aX f 0 = 0 :=
  Finsupp.sum_zero_index

private theorem extendPairChain_add {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R m) (c₁ c₂ : (G × Basis n) →₀ R) :
    extendPairChain aX f (c₁ + c₂) = extendPairChain aX f c₁ + extendPairChain aX f c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem extendPairChain_single {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R m) (g : G) (b : Basis n) (r : R) :
    extendPairChain aX f (Finsupp.single (g, b) r) = r • pairAct aX g (f b) :=
  Finsupp.sum_single_index (zero_smul R _)

private theorem extendPairChain_smul {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R m) (a : R) (c : (G × Basis n) →₀ R) :
    extendPairChain aX f (a • c) = a • extendPairChain aX f c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, extendPairChain_add, extendPairChain_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, extendPairChain_single, extendPairChain_single, mul_smul]

private theorem extendPairChain_freeAct {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R m) (g : G) (c : (G × Basis n) →₀ R) :
    extendPairChain aX f (freeAct g c) = pairAct aX g (extendPairChain aX f c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [freeAct_add, extendPairChain_add, extendPairChain_add, pairAct_add, h₁, h₂]
  · intro x r
    rw [freeAct_single, extendPairChain_single, extendPairChain_single, pairAct_smul,
      pairAct_pairAct]

private theorem extendPairChain_freeExtend {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m k : ℕ}
    (f : Basis m → PairChain X R k) (g : Basis n → (G × Basis m) →₀ R)
    (c : (G × Basis n) →₀ R) :
    extendPairChain aX f (freeExtend g c) =
      extendPairChain aX (fun b ↦ extendPairChain aX f (g b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [freeExtend_add, extendPairChain_add, extendPairChain_add, h₁, h₂]
  · intro x r
    rw [freeExtend_single, extendPairChain_smul, extendPairChain_freeAct, extendPairChain_single]

private theorem extendPairChain_sub_fun {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f₁ f₂ : Basis n → PairChain X R m) (c : (G × Basis n) →₀ R) :
    extendPairChain aX (fun b ↦ f₁ b - f₂ b) c =
      extendPairChain aX f₁ c - extendPairChain aX f₂ c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendPairChain_add, extendPairChain_add, extendPairChain_add, h₁, h₂]
    abel
  · intro x r
    rw [extendPairChain_single, extendPairChain_single, extendPairChain_single]
    have hsub : pairAct aX x.1 (f₁ x.2 - f₂ x.2) =
        pairAct aX x.1 (f₁ x.2) - pairAct aX x.1 (f₂ x.2) := by
      have hneg : pairAct aX x.1 (-f₂ x.2) = -pairAct aX x.1 (f₂ x.2) := by
        simpa using pairAct_smul aX x.1 (-1 : R) (f₂ x.2)
      rw [sub_eq_add_neg, pairAct_add, hneg, ← sub_eq_add_neg]
    rw [hsub, smul_sub]

private theorem extendSChain_sub_fun {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f₁ f₂ : Basis n → SChain X R m) (c : (G × Basis n) →₀ R) :
    extendSChain aX (fun b ↦ f₁ b - f₂ b) c =
      extendSChain aX f₁ c - extendSChain aX f₂ c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, extendSChain_add, extendSChain_add, h₁, h₂]
    abel
  · intro x r
    rw [extendSChain_single, extendSChain_single, extendSChain_single]
    have hsub : actSChain aX x.1 (f₁ x.2 - f₂ x.2) =
        actSChain aX x.1 (f₁ x.2) - actSChain aX x.1 (f₂ x.2) := by
      have hneg : actSChain aX x.1 (-f₂ x.2) = -actSChain aX x.1 (f₂ x.2) := by
        simpa using actSChain_smul aX x.1 (-1 : R) (f₂ x.2)
      rw [sub_eq_add_neg, actSChain_add, hneg, ← sub_eq_add_neg]
    rw [hsub, smul_sub]

private theorem pairBdry_extendPairChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → PairChain X R (m + 1)) (c : (G × Basis n) →₀ R) :
    pairBdry X R (extendPairChain aX f c) =
      extendPairChain aX (fun b ↦ pairBdry X R (f b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendPairChain_add, pairBdry_add, extendPairChain_add, h₁, h₂]
  · intro x r
    rw [extendPairChain_single, pairBdry_smul, ← pairAct_pairBdry, extendPairChain_single]

private theorem awChain_extendSChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) (c : (G × Basis n) →₀ R) :
    awChain X R (extendSChain aX f c) =
      extendPairChain aX (fun b ↦ awChain X R (f b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, awChain_add, extendPairChain_add, h₁, h₂]
  · intro x r
    rw [extendSChain_single, awChain_smul, ← pairAct_awChain, extendPairChain_single]

private theorem evalPair_extendPairChain_of_inv {G : Type} [AddCommGroup G]
    {X : SemiSimplicialSet} {R : Type} [CommRing R] {Basis : ℕ → Type} {aX : FreeGAction G X}
    {p q n m : ℕ} (hpq : p + q = m) {φ : SCochain X R p} {ψ : SCochain X R q}
    (hφ : IsGInvariantSCochain aX φ) (hψ : IsGInvariantSCochain aX ψ)
    (f : Basis n → PairChain X R m) (c : (G × Basis n) →₀ R) :
    evalPair hpq φ ψ (extendPairChain aX f c) =
      c.sum fun x r ↦ r * evalPair hpq φ ψ (f x.2) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendPairChain_add, evalPair_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  · intro x r
    rw [extendPairChain_single, evalPair_smul, evalPair_pairAct hpq hφ hψ,
      Finsupp.sum_single_index (zero_mul _)]

private theorem evalPair_extendPairChain_bdryGen_eq_zero {G : Type} [AddCommGroup G]
    {X : SemiSimplicialSet} {R : Type} [CommRing R] (C : FreeGComplex G R)
    {aX : FreeGAction G X} {p q n m : ℕ} (hpq : p + q = m)
    {φ : SCochain X R p} {ψ : SCochain X R q}
    (hφ : IsGInvariantSCochain aX φ) (hψ : IsGInvariantSCochain aX ψ)
    (f : C.Basis n → PairChain X R m) (b : C.Basis (n + 1)) :
    evalPair hpq φ ψ (extendPairChain aX f (C.bdryGen b)) = 0 := by
  rw [evalPair_extendPairChain_of_inv hpq hφ hψ]
  exact C.bdry_inAugIdeal b (fun b' ↦ evalPair hpq φ ψ (f b'))

/-! ### 2. Canonical Bar Lift `phiGen`, Tensor Lift `pairPhiC`, and `awHomotopyGen` -/

/-- Canonical `G`-equivariant chain lift `Φ : C_*(G) → C_*(EG)` on basis generators. -/
noncomputable def phiGen {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) : ∀ n : ℕ, C.Basis n → SChain (barSimplicialSet G) R n
  | 0, _ => Finsupp.single (barZeroVertex G) 1
  | n + 1, b =>
    barContract G R (extendSChain (barFreeGAction G) (phiGen C n) (C.bdryGen b))

/-- `phiGen C 0 b` has augmentation `1`. -/
theorem sAug_phiGen_zero {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) (b : C.Basis 0) :
    sAug (barSimplicialSet G) R (phiGen C 0 b) = 1 := by
  rw [show phiGen C 0 b = Finsupp.single (barZeroVertex G) (1 : R) from rfl, sAug_single]

/-- `phiGen` is a chain map: `∂ (Φ b) = Φ (∂ b)`. -/
theorem sBdry_phiGen {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) :
    ∀ (n : ℕ) (b : C.Basis (n + 1)),
      sBdry (barSimplicialSet G) R (phiGen C (n + 1) b) =
        extendSChain (barFreeGAction G) (phiGen C n) (C.bdryGen b)
  | 0, b => by
    change sBdry (barSimplicialSet G) R
      (barContract G R (extendSChain (barFreeGAction G) (phiGen C 0) (C.bdryGen b))) = _
    rw [sBdry_barContract_zero, sAug_extendSChain]
    have haug : ((C.bdryGen b).sum fun x r ↦
        r * sAug (barSimplicialSet G) R (phiGen C 0 x.2)) = 0 :=
      C.bdry_inAugIdeal b (fun b' ↦ sAug (barSimplicialSet G) R (phiGen C 0 b'))
    rw [haug, zero_smul, sub_zero]
  | n + 1, b => by
    change sBdry (barSimplicialSet G) R
      (barContract G R (extendSChain (barFreeGAction G) (phiGen C (n + 1)) (C.bdryGen b))) = _
    have h := sBdry_barContract_succ G R
      (extendSChain (barFreeGAction G) (phiGen C (n + 1)) (C.bdryGen b))
    have hbdry : sBdry (barSimplicialSet G) R
        (extendSChain (barFreeGAction G) (phiGen C (n + 1)) (C.bdryGen b)) = 0 := by
      rw [sBdry_extendSChain]
      have hfun : (fun b' ↦ sBdry (barSimplicialSet G) R (phiGen C (n + 1) b')) =
          (fun b' ↦ extendSChain (barFreeGAction G) (phiGen C n) (C.bdryGen b')) :=
        funext (sBdry_phiGen C n)
      rw [hfun, ← extendSChain_freeExtend, C.bdry_bdry, extendSChain_zero]
    rw [hbdry, barContract_zero, add_zero] at h
    exact h

/-- Tensor product lift `Φ ⊗ Φ : (C ⊗ C)_n → PairChain (barSimplicialSet G) R n`. -/
noncomputable def pairPhiC {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (z : FreePairElem G C.Basis n →₀ R) :
    PairChain (barSimplicialSet G) R n :=
  z.sum fun x r ↦
    r • pairTensor (barSimplicialSet G) R x.hpq
      (actSChain (barFreeGAction G) x.g₁ (phiGen C x.p x.b₁))
      (actSChain (barFreeGAction G) x.g₂ (phiGen C x.q x.b₂))

@[simp]
private theorem pairPhiC_zero {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} :
    pairPhiC C (0 : FreePairElem G C.Basis n →₀ R) = 0 :=
  Finsupp.sum_zero_index

private theorem pairPhiC_add {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (z₁ z₂ : FreePairElem G C.Basis n →₀ R) :
    pairPhiC C (z₁ + z₂) = pairPhiC C z₁ + pairPhiC C z₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem pairPhiC_single {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (x : FreePairElem G C.Basis n) (r : R) :
    pairPhiC C (Finsupp.single x r) =
      r • pairTensor (barSimplicialSet G) R x.hpq
        (actSChain (barFreeGAction G) x.g₁ (phiGen C x.p x.b₁))
        (actSChain (barFreeGAction G) x.g₂ (phiGen C x.q x.b₂)) :=
  Finsupp.sum_single_index (zero_smul R _)

private theorem pairPhiC_smul {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (a : R) (z : FreePairElem G C.Basis n →₀ R) :
    pairPhiC C (a • z) = a • pairPhiC C z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, pairPhiC_add, pairPhiC_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, pairPhiC_single, pairPhiC_single, mul_smul]

private theorem pairPhiC_freePairAct {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (g : G) (z : FreePairElem G C.Basis n →₀ R) :
    pairPhiC C (freePairAct g z) = pairAct (barFreeGAction G) g (pairPhiC C z) := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [freePairAct_add, pairPhiC_add, pairPhiC_add, pairAct_add, h₁, h₂]
  · intro x r
    rw [freePairAct_single, pairPhiC_single, pairPhiC_single, pairAct_smul, pairAct_pairTensor,
      actSChain_actSChain, actSChain_actSChain]

private theorem pairPhiC_freeDiagExtend {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (c : (G × C.Basis n) →₀ R) :
    pairPhiC C (freeDiagExtend C.diagGen c) =
      extendPairChain (barFreeGAction G) (fun b ↦ pairPhiC C (C.diagGen b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [freeDiagExtend_add, pairPhiC_add, extendPairChain_add, h₁, h₂]
  · intro x r
    rw [freeDiagExtend_single, pairPhiC_smul, pairPhiC_freePairAct, extendPairChain_single]

private theorem pairAug_pairPhiC_zero {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) (z : FreePairElem G C.Basis 0 →₀ R) :
    pairAug (barSimplicialSet G) R (pairPhiC C z) = z.sum fun _ r ↦ r := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [pairPhiC_add, pairAug_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  · intro x r
    rcases x with ⟨p, q, hpq, g₁, b₁, g₂, b₂⟩
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [pairPhiC_single, Finsupp.sum_single_index rfl]
    change pairAug (barSimplicialSet G) R
      (r • pairTensor (barSimplicialSet G) R hpq
        (actSChain (barFreeGAction G) g₁ (Finsupp.single (barZeroVertex G) 1))
        (actSChain (barFreeGAction G) g₂ (Finsupp.single (barZeroVertex G) 1))) = r
    rw [actSChain_single, actSChain_single, pairTensor_single, Finsupp.smul_single, smul_eq_mul,
      mul_one, mul_one, pairAug_single]

private theorem pairTensor_extendSChain_left {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {p q n : ℕ} (hpq : p + q = n) (g₁ g₂ : G) (b₂ : C.Basis q)
    (c : (G × C.Basis p) →₀ R) :
    pairTensor (barSimplicialSet G) R hpq
      (actSChain (barFreeGAction G) g₁ (extendSChain (barFreeGAction G) (phiGen C p) c))
      (actSChain (barFreeGAction G) g₂ (phiGen C q b₂)) =
    pairPhiC C (c.sum fun y r ↦
      Finsupp.single (⟨p, q, hpq, g₁ + y.1, y.2, g₂, b₂⟩ : FreePairElem G C.Basis n) r) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, actSChain_add, pairTensor_add_left,
      Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _) (fun _ _ _ ↦ Finsupp.single_add _ _ _),
      pairPhiC_add, h₁, h₂]
  · intro y r
    rw [extendSChain_single, actSChain_smul, actSChain_actSChain, pairTensor_smul_left,
      Finsupp.sum_single_index (Finsupp.single_zero _), pairPhiC_single]

private theorem pairTensor_extendSChain_right {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {p q n : ℕ} (hpq : p + q = n) (g₁ g₂ : G) (b₁ : C.Basis p)
    (s : R) (c : (G × C.Basis q) →₀ R) :
    s • pairTensor (barSimplicialSet G) R hpq
      (actSChain (barFreeGAction G) g₁ (phiGen C p b₁))
      (actSChain (barFreeGAction G) g₂ (extendSChain (barFreeGAction G) (phiGen C q) c)) =
    pairPhiC C (c.sum fun y r ↦
      Finsupp.single (⟨p, q, hpq, g₁, b₁, g₂ + y.1, y.2⟩ : FreePairElem G C.Basis n) (s * r)) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, actSChain_add, pairTensor_add_right, smul_add,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add]),
      pairPhiC_add, h₁, h₂]
  · intro y r
    rw [extendSChain_single, actSChain_smul, actSChain_actSChain, pairTensor_smul_right,
      smul_smul, Finsupp.sum_single_index (by simp), pairPhiC_single]

private theorem pairBdry_pairPhiC {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n : ℕ} (z : FreePairElem G C.Basis (n + 1) →₀ R) :
    pairBdry (barSimplicialSet G) R (pairPhiC C z) =
      pairPhiC C (freePairBdry C.bdryGen z) := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [pairPhiC_add, pairBdry_add, freePairBdry_add, pairPhiC_add, h₁, h₂]
  · intro x r
    rw [pairPhiC_single, pairBdry_smul, freePairBdry_single, pairPhiC_smul]
    congr 1
    rcases x with ⟨p, q, hpq, g₁, b₁, g₂, b₂⟩
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        rw [pairBdry_pairTensor_zero_succ, ← actSChain_sBdry, sBdry_phiGen]
        have h1 : pairTensor (barSimplicialSet G) R (by omega : 0 + q' = n)
            (actSChain (barFreeGAction G) g₁ (phiGen C 0 b₁))
            (actSChain (barFreeGAction G) g₂
              (extendSChain (barFreeGAction G) (phiGen C q') (C.bdryGen b₂))) =
            ((-1 : R) ^ 0) • pairTensor (barSimplicialSet G) R (by omega : 0 + q' = n)
              (actSChain (barFreeGAction G) g₁ (phiGen C 0 b₁))
              (actSChain (barFreeGAction G) g₂
                (extendSChain (barFreeGAction G) (phiGen C q') (C.bdryGen b₂))) := by
          rw [pow_zero, one_smul]
        rw [h1, pairTensor_extendSChain_right, freePairBdryCell_zero_succ]
    | succ p' =>
      cases q with
      | zero =>
        rw [pairBdry_pairTensor_succ_zero, ← actSChain_sBdry, sBdry_phiGen,
          pairTensor_extendSChain_left, freePairBdryCell_succ_zero]
      | succ q' =>
        rw [pairBdry_pairTensor_succ_succ, ← actSChain_sBdry, ← actSChain_sBdry,
          sBdry_phiGen, sBdry_phiGen, pairTensor_extendSChain_left,
          pairTensor_extendSChain_right, ← pairPhiC_add]
        rfl

private theorem evalPair_pairPhiC_of_inv {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {p q n : ℕ} (hpq : p + q = n)
    {φ : SCochain (barSimplicialSet G) R p} {ψ : SCochain (barSimplicialSet G) R q}
    (hφ : IsGInvariantSCochain (barFreeGAction G) φ)
    (hψ : IsGInvariantSCochain (barFreeGAction G) ψ)
    (z : FreePairElem G C.Basis n →₀ R) :
    evalPair hpq φ ψ (pairPhiC C z) =
      z.sum fun x r ↦
        r * (if hu : x.p = p then
              if hv : x.q = q then
                evalSCochain φ (phiGen C p (hu ▸ x.b₁)) *
                  evalSCochain ψ (phiGen C q (hv ▸ x.b₂))
              else 0
            else 0) := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [pairPhiC_add, evalPair_add, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  · intro x r
    rw [pairPhiC_single, evalPair_smul, Finsupp.sum_single_index (zero_mul _)]
    congr 1
    rcases x with ⟨px, qx, hpx, g₁, b₁, g₂, b₂⟩
    by_cases hu : px = p
    · subst hu
      have hv : qx = q := by omega
      subst hv
      rw [dite_eq_left rfl, dite_eq_left rfl, evalPair_pairTensor,
        evalSCochain_actSChain hφ, evalSCochain_actSChain hψ]
    · rw [dite_eq_right hu]
      exact evalPair_pairTensor_ne hpq hpx hu φ ψ _ _

/-- Explicit chain homotopy `K : C_*(G) → PairChain (barSimplicialSet G) R (* + 1)` between
`AW ∘ Φ` and `(Φ ⊗ Φ) ∘ Δ`. -/
noncomputable def awHomotopyGen {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) :
    ∀ n : ℕ, C.Basis n → PairChain (barSimplicialSet G) R (n + 1)
  | 0, b =>
    pairContract G R (awChain (barSimplicialSet G) R (phiGen C 0 b) - pairPhiC C (C.diagGen b))
  | n + 1, b =>
    pairContract G R
      (awChain (barSimplicialSet G) R (phiGen C (n + 1) b) - pairPhiC C (C.diagGen b) -
        extendPairChain (barFreeGAction G) (awHomotopyGen C n) (C.bdryGen b))

private theorem pairBdry_awHomotopyGen_zero {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) (b : C.Basis 0) :
    pairBdry (barSimplicialSet G) R (awHomotopyGen C 0 b) =
      awChain (barSimplicialSet G) R (phiGen C 0 b) - pairPhiC C (C.diagGen b) := by
  change pairBdry (barSimplicialSet G) R (pairContract G R _) = _
  rw [pairBdry_pairContract_zero]
  have haug : pairAug (barSimplicialSet G) R
      (awChain (barSimplicialSet G) R (phiGen C 0 b) - pairPhiC C (C.diagGen b)) = 0 := by
    have hneg : pairAug (barSimplicialSet G) R (-pairPhiC C (C.diagGen b)) =
        -pairAug (barSimplicialSet G) R (pairPhiC C (C.diagGen b)) := by
      have := pairAug_add (barSimplicialSet G) R (pairPhiC C (C.diagGen b))
        (-pairPhiC C (C.diagGen b))
      rw [add_neg_cancel, pairAug_zero] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    rw [sub_eq_add_neg, pairAug_add, hneg, pairAug_awChain, sAug_phiGen_zero,
      pairAug_pairPhiC_zero, C.diag_aug, add_neg_cancel]
  rw [haug, zero_smul, sub_zero]

private theorem pairBdry_awHomotopyGen_succ {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) :
    ∀ (n : ℕ) (b : C.Basis (n + 1)),
      pairBdry (barSimplicialSet G) R (awHomotopyGen C (n + 1) b) +
        extendPairChain (barFreeGAction G) (awHomotopyGen C n) (C.bdryGen b) =
      awChain (barSimplicialSet G) R (phiGen C (n + 1) b) - pairPhiC C (C.diagGen b)
  | 0, b => by
    change pairBdry (barSimplicialSet G) R (pairContract G R _) + _ = _
    have h := pairBdry_pairContract_succ G R
      (awChain (barSimplicialSet G) R (phiGen C 1 b) - pairPhiC C (C.diagGen b) -
        extendPairChain (barFreeGAction G) (awHomotopyGen C 0) (C.bdryGen b))
    have hbdry : pairBdry (barSimplicialSet G) R
        (awChain (barSimplicialSet G) R (phiGen C 1 b) - pairPhiC C (C.diagGen b) -
          extendPairChain (barFreeGAction G) (awHomotopyGen C 0) (C.bdryGen b)) = 0 := by
      rw [pairBdry_sub, pairBdry_sub, pairBdry_awChain, sBdry_phiGen, awChain_extendSChain,
        pairBdry_pairPhiC, C.diag_bdry, pairPhiC_freeDiagExtend, pairBdry_extendPairChain]
      have hfun : (fun b' ↦ pairBdry (barSimplicialSet G) R (awHomotopyGen C 0 b')) =
          (fun b' ↦ awChain (barSimplicialSet G) R (phiGen C 0 b') - pairPhiC C (C.diagGen b')) :=
        funext (pairBdry_awHomotopyGen_zero C)
      rw [hfun, extendPairChain_sub_fun, sub_self]
    rw [hbdry, pairContract_zero, add_zero] at h
    rw [h, sub_add_cancel]
  | n + 1, b => by
    change pairBdry (barSimplicialSet G) R (pairContract G R _) + _ = _
    have h := pairBdry_pairContract_succ G R
      (awChain (barSimplicialSet G) R (phiGen C (n + 2) b) - pairPhiC C (C.diagGen b) -
        extendPairChain (barFreeGAction G) (awHomotopyGen C (n + 1)) (C.bdryGen b))
    have hbdry : pairBdry (barSimplicialSet G) R
        (awChain (barSimplicialSet G) R (phiGen C (n + 2) b) - pairPhiC C (C.diagGen b) -
          extendPairChain (barFreeGAction G) (awHomotopyGen C (n + 1)) (C.bdryGen b)) = 0 := by
      rw [pairBdry_sub, pairBdry_sub, pairBdry_awChain, sBdry_phiGen, awChain_extendSChain,
        pairBdry_pairPhiC, C.diag_bdry, pairPhiC_freeDiagExtend, pairBdry_extendPairChain]
      have hfun : (fun b' ↦ pairBdry (barSimplicialSet G) R (awHomotopyGen C (n + 1) b')) =
          (fun b' ↦ (awChain (barSimplicialSet G) R (phiGen C (n + 1) b') -
            pairPhiC C (C.diagGen b')) -
            extendPairChain (barFreeGAction G) (awHomotopyGen C n) (C.bdryGen b')) := by
        funext b'
        exact eq_sub_of_add_eq (pairBdry_awHomotopyGen_succ C n b')
      rw [hfun, extendPairChain_sub_fun, extendPairChain_sub_fun, ← extendPairChain_freeExtend,
        C.bdry_bdry, extendPairChain_zero, sub_zero, sub_self]
    rw [hbdry, pairContract_zero, add_zero] at h
    rw [h, sub_add_cancel]

/-- Fundamental cup-product formula on `phiGen`: evaluating `sCup hpq φ ψ` of `G`-invariant
cocycles on `phiGen C n b` equals evaluating `(φ, ψ)` on `pairPhiC C (C.diagGen b)`. -/
theorem evalSCochain_sCup_phiGen {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {p q n : ℕ} (hpq : p + q = n)
    {φ : SCochain (barSimplicialSet G) R p} {ψ : SCochain (barSimplicialSet G) R q}
    (hφinv : IsGInvariantSCochain (barFreeGAction G) φ)
    (hψinv : IsGInvariantSCochain (barFreeGAction G) ψ)
    (hφcoc : sCobdry φ = 0) (hψcoc : sCobdry ψ = 0) (b : C.Basis n) :
    evalSCochain (sCup hpq φ ψ) (phiGen C n b) =
      evalPair hpq φ ψ (pairPhiC C (C.diagGen b)) := by
  rw [← evalPair_awChain hpq φ ψ]
  apply sub_eq_zero.mp
  rw [← evalPair_sub]
  cases n with
  | zero =>
    rw [← pairBdry_awHomotopyGen_zero C b]
    exact evalPair_pairBdry_of_cocycles hpq hφcoc hψcoc _
  | succ m =>
    rw [← pairBdry_awHomotopyGen_succ C m b, evalPair_add,
      evalPair_pairBdry_of_cocycles hpq hφcoc hψcoc,
      evalPair_extendPairChain_bdryGen_eq_zero C hpq hφinv hψinv, add_zero]

/-! ### 3. Equivariant Chain Maps, Exact Complex Lifts, and Bar Homotopy -/

/-- A `G`-equivariant, augmentation-preserving chain map `C_*(X; R) → C_*(Y; R)`. -/
structure EquivChainMap {G : Type} [AddCommGroup G] {X Y : SemiSimplicialSet}
    {R : Type} [CommRing R] (aX : FreeGAction G X) (aY : FreeGAction G Y) where
  /-- Component map in each degree `q`. -/
  toFun : ∀ q : ℕ, SChain X R q → SChain Y R q
  /-- Preservation of zero. -/
  map_zero : ∀ q, toFun q 0 = 0
  /-- Additivity. -/
  map_add : ∀ q c₁ c₂, toFun q (c₁ + c₂) = toFun q c₁ + toFun q c₂
  /-- Scalar linearity. -/
  map_smul : ∀ q (a : R) c, toFun q (a • c) = a • toFun q c
  /-- `G`-equivariance. -/
  map_act : ∀ q g c, toFun q (actSChain aX g c) = actSChain aY g (toFun q c)
  /-- Preservation of augmentation at degree `0`. -/
  map_aug : ∀ c, sAug Y R (toFun 0 c) = sAug X R c
  /-- Commutation with the boundary operator. -/
  map_bdry : ∀ q c, sBdry Y R (toFun (q + 1) c) = toFun q (sBdry X R c)

/-- Composition of two `EquivChainMap`s. -/
def EquivChainMap.comp {G : Type} [AddCommGroup G] {X Y Z : SemiSimplicialSet}
    {R : Type} [CommRing R] {aX : FreeGAction G X} {aY : FreeGAction G Y} {aZ : FreeGAction G Z}
    (g : EquivChainMap (R := R) aY aZ) (f : EquivChainMap (R := R) aX aY) :
    EquivChainMap (R := R) aX aZ where
  toFun q c := g.toFun q (f.toFun q c)
  map_zero q := by rw [f.map_zero, g.map_zero]
  map_add q c₁ c₂ := by rw [f.map_add, g.map_add]
  map_smul q a c := by rw [f.map_smul, g.map_smul]
  map_act q x c := by rw [f.map_act, g.map_act]
  map_aug c := by rw [g.map_aug, f.map_aug]
  map_bdry q c := by rw [g.map_bdry, f.map_bdry]

/-- Induced `EquivChainMap` from an `EquivSemiSimplicialMap`. -/
noncomputable def EquivChainMap.ofEquivMap {G : Type} [AddCommGroup G] {X Y : SemiSimplicialSet}
    {R : Type} [CommRing R] {aX : FreeGAction G X} {aY : FreeGAction G Y}
    (f : EquivSemiSimplicialMap aX aY) : EquivChainMap (R := R) aX aY where
  toFun _ c := pushforwardSChain f.toSemiSimplicialMap c
  map_zero _ := pushforwardSChain_zero _
  map_add _ c₁ c₂ := pushforwardSChain_add _ c₁ c₂
  map_smul _ a c := pushforwardSChain_smul _ a c
  map_act _ g c := pushforwardSChain_actSChain f g c
  map_aug c := sAug_pushforwardSChain _ c
  map_bdry _ c := (pushforwardSChain_sBdry _ c).symm

private theorem equivChainMap_extendSChain {G : Type} [AddCommGroup G] {X Y : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} {aX : FreeGAction G X} {aY : FreeGAction G Y}
    (F : EquivChainMap (R := R) aX aY) {n m : ℕ} (f : Basis n → SChain X R m)
    (c : (G × Basis n) →₀ R) :
    F.toFun m (extendSChain aX f c) = extendSChain aY (fun b ↦ F.toFun m (f b)) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · rw [extendSChain_zero, extendSChain_zero, F.map_zero]
  · intro c₁ c₂ h₁ h₂
    rw [extendSChain_add, F.map_add, extendSChain_add, h₁, h₂]
  · intro x r
    rw [extendSChain_single, F.map_smul, F.map_act, extendSChain_single]

/-- A `G`-equivariant chain lift of `C` into `(X, aX)` defined through degree `N`. -/
structure ChainLift {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (C : FreeGComplex G R) (aX : FreeGAction G X) (N : ℕ) where
  /-- Image of basis generators in degree `n ≤ N`. -/
  gen : ∀ n, n ≤ N → C.Basis n → SChain X R n
  /-- Degree-0 generators map to chains of augmentation `1`. -/
  aug_zero : ∀ b : C.Basis 0, sAug X R (gen 0 (Nat.zero_le N) b) = 1
  /-- Chain map condition `∂ (gen (n + 1) b) = extend (gen n) (∂ b)`. -/
  bdry_eq : ∀ n (hn : n + 1 ≤ N) (b : C.Basis (n + 1)),
    sBdry X R (gen (n + 1) hn b) =
      extendSChain aX (gen n (Nat.le_of_succ_le hn)) (C.bdryGen b)

/-- Existence of a `ChainLift` up to degree `N` whenever `C_*(X; R)` is acyclic below degree `N`. -/
theorem exists_chainLift {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (C : FreeGComplex G R) (aX : FreeGAction G X) (x0 : X.Simplex 0) :
    ∀ N : ℕ,
      (1 ≤ N → ∀ c : SChain X R 0, sAug X R c = 0 → ∃ d : SChain X R 1, sBdry X R d = c) →
      (∀ q : ℕ, q + 1 < N → ∀ c : SChain X R (q + 1), sBdry X R c = 0 →
        ∃ d : SChain X R (q + 2), sBdry X R d = c) →
      Nonempty (ChainLift C aX N)
  | 0, _, _ =>
    ⟨{ gen := fun n hn _ ↦
         match n, hn with
         | 0, _ => Finsupp.single x0 1
       aug_zero := fun _ ↦ sAug_single _ _
       bdry_eq := fun _ hn _ ↦ absurd hn (by omega) }⟩
  | 1, hEx0, _ => by
    classical
    have hex : ∀ b : C.Basis 1,
        ∃ d : SChain X R 1,
          sBdry X R d = extendSChain aX (fun _ : C.Basis 0 ↦ Finsupp.single x0 (1 : R))
            (C.bdryGen b) := by
      intro b
      apply hEx0 le_rfl
      rw [sAug_extendSChain]
      exact C.bdry_inAugIdeal b (fun _ ↦ sAug X R (Finsupp.single x0 1))
    refine ⟨{ gen := fun n hn b ↦
                match n, hn, b with
                | 0, _, _ => Finsupp.single x0 1
                | 1, _, b => Classical.choose (hex b)
              aug_zero := fun _ ↦ sAug_single _ _
              bdry_eq := fun n hn b ↦ ?_ }⟩
    cases n with
    | zero => exact Classical.choose_spec (hex b)
    | succ m => exact absurd hn (by omega)
  | N + 2, hEx0, hExS => by
    classical
    obtain ⟨prev⟩ := exists_chainLift C aX x0 (N + 1)
      (fun _ ↦ hEx0 (by omega)) (fun q hq ↦ hExS q (by omega))
    have hex : ∀ b : C.Basis (N + 2),
        ∃ d : SChain X R (N + 2),
          sBdry X R d = extendSChain aX (prev.gen (N + 1) le_rfl) (C.bdryGen b) := by
      intro b
      apply hExS N (by omega)
      rw [sBdry_extendSChain]
      have hfun : (fun b' ↦ sBdry X R (prev.gen (N + 1) le_rfl b')) =
          (fun b' ↦ extendSChain aX (prev.gen N (Nat.le_succ N)) (C.bdryGen b')) :=
        funext (prev.bdry_eq N le_rfl)
      rw [hfun, ← extendSChain_freeExtend, C.bdry_bdry, extendSChain_zero]
    refine ⟨{ gen := fun n hn b ↦
                if hle : n ≤ N + 1 then prev.gen n hle b
                else
                  have heq : n = N + 2 := by omega
                  heq ▸ Classical.choose (hex (heq ▸ b))
              aug_zero := fun b ↦ by
                simp only [Nat.zero_le, dite_true]
                exact prev.aug_zero b
              bdry_eq := fun n hn b ↦ ?_ }⟩
    by_cases hle : n + 1 ≤ N + 1
    · have hle' : n ≤ N + 1 := Nat.le_of_succ_le hle
      simp only [hle, hle', dite_true]
      exact prev.bdry_eq n hle b
    · have hnEq : n = N + 1 := by omega
      subst hnEq
      have hnot : ¬ (N + 2 ≤ N + 1) := by omega
      simp only [hnot, le_rfl, dite_false, dite_true]
      exact Classical.choose_spec (hex b)

/-- Explicit chain homotopy on `EG` between `F ∘ lift` and `phiGen C`, up to degree `N`. -/
noncomputable def barHomotopyGen {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (C : FreeGComplex G R) {aX : FreeGAction G X} {N : ℕ}
    (lift : ChainLift C aX N) (F : EquivChainMap (R := R) aX (barFreeGAction G)) :
    ∀ n : ℕ, n ≤ N → C.Basis n → SChain (barSimplicialSet G) R (n + 1)
  | 0, hn, b => barContract G R (F.toFun 0 (lift.gen 0 hn b) - phiGen C 0 b)
  | n + 1, hn, b =>
    barContract G R
      (F.toFun (n + 1) (lift.gen (n + 1) hn b) - phiGen C (n + 1) b -
        extendSChain (barFreeGAction G) (barHomotopyGen C lift F n (Nat.le_of_succ_le hn))
          (C.bdryGen b))

private theorem sBdry_barHomotopyGen_zero {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (C : FreeGComplex G R) {aX : FreeGAction G X} {N : ℕ}
    (lift : ChainLift C aX N) (F : EquivChainMap (R := R) aX (barFreeGAction G)) (b : C.Basis 0) :
    sBdry (barSimplicialSet G) R (barHomotopyGen C lift F 0 (Nat.zero_le N) b) =
      F.toFun 0 (lift.gen 0 (Nat.zero_le N) b) - phiGen C 0 b := by
  change sBdry (barSimplicialSet G) R (barContract G R _) = _
  rw [sBdry_barContract_zero, sAug_sub, F.map_aug, lift.aug_zero, sAug_phiGen_zero, sub_self,
    zero_smul, sub_zero]

private theorem sBdry_barHomotopyGen_succ {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (C : FreeGComplex G R) {aX : FreeGAction G X} {N : ℕ}
    (lift : ChainLift C aX N) (F : EquivChainMap (R := R) aX (barFreeGAction G)) :
    ∀ (n : ℕ) (hn : n + 1 ≤ N) (b : C.Basis (n + 1)),
      sBdry (barSimplicialSet G) R (barHomotopyGen C lift F (n + 1) hn b) +
        extendSChain (barFreeGAction G) (barHomotopyGen C lift F n (Nat.le_of_succ_le hn))
          (C.bdryGen b) =
      F.toFun (n + 1) (lift.gen (n + 1) hn b) - phiGen C (n + 1) b
  | 0, hn, b => by
    change sBdry (barSimplicialSet G) R (barContract G R _) + _ = _
    have h := sBdry_barContract_succ G R
      (F.toFun 1 (lift.gen 1 hn b) - phiGen C 1 b -
        extendSChain (barFreeGAction G) (barHomotopyGen C lift F 0 (Nat.zero_le N)) (C.bdryGen b))
    have hbdry : sBdry (barSimplicialSet G) R
        (F.toFun 1 (lift.gen 1 hn b) - phiGen C 1 b -
          extendSChain (barFreeGAction G) (barHomotopyGen C lift F 0 (Nat.zero_le N))
            (C.bdryGen b)) = 0 := by
      rw [sBdry_sub, sBdry_sub, F.map_bdry, lift.bdry_eq, equivChainMap_extendSChain,
        sBdry_phiGen, sBdry_extendSChain]
      have hfun : (fun b' ↦ sBdry (barSimplicialSet G) R
            (barHomotopyGen C lift F 0 (Nat.zero_le N) b')) =
          (fun b' ↦ F.toFun 0 (lift.gen 0 (Nat.zero_le N) b') - phiGen C 0 b') :=
        funext (sBdry_barHomotopyGen_zero C lift F)
      rw [hfun, extendSChain_sub_fun, sub_self]
    rw [hbdry, barContract_zero, add_zero] at h
    rw [h, sub_add_cancel]
  | n + 1, hn, b => by
    change sBdry (barSimplicialSet G) R (barContract G R _) + _ = _
    have h := sBdry_barContract_succ G R
      (F.toFun (n + 2) (lift.gen (n + 2) hn b) - phiGen C (n + 2) b -
        extendSChain (barFreeGAction G) (barHomotopyGen C lift F (n + 1) (Nat.le_of_succ_le hn))
          (C.bdryGen b))
    have hbdry : sBdry (barSimplicialSet G) R
        (F.toFun (n + 2) (lift.gen (n + 2) hn b) - phiGen C (n + 2) b -
          extendSChain (barFreeGAction G) (barHomotopyGen C lift F (n + 1) (Nat.le_of_succ_le hn))
            (C.bdryGen b)) = 0 := by
      rw [sBdry_sub, sBdry_sub, F.map_bdry, lift.bdry_eq, equivChainMap_extendSChain,
        sBdry_phiGen, sBdry_extendSChain]
      have hfun : (fun b' ↦ sBdry (barSimplicialSet G) R
            (barHomotopyGen C lift F (n + 1) (Nat.le_of_succ_le hn) b')) =
          (fun b' ↦ (F.toFun (n + 1) (lift.gen (n + 1) (Nat.le_of_succ_le hn) b') -
            phiGen C (n + 1) b') -
            extendSChain (barFreeGAction G)
              (barHomotopyGen C lift F n (Nat.le_of_succ_le (Nat.le_of_succ_le hn)))
              (C.bdryGen b')) := by
        funext b'
        exact eq_sub_of_add_eq (sBdry_barHomotopyGen_succ C lift F n (Nat.le_of_succ_le hn) b')
      rw [hfun, extendSChain_sub_fun, extendSChain_sub_fun, ← extendSChain_freeExtend,
        C.bdry_bdry, extendSChain_zero, sub_zero, sub_self]
    rw [hbdry, barContract_zero, add_zero] at h
    rw [h, sub_add_cancel]

/-- Any `G`-invariant cocycle on `EG` evaluates identically on `F (lift.gen N b)` and
`phiGen C N b`. -/
theorem evalSCochain_F_lift_eq_phiGen {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (C : FreeGComplex G R) {aX : FreeGAction G X} {N : ℕ}
    (lift : ChainLift C aX N) (F : EquivChainMap (R := R) aX (barFreeGAction G))
    {φ : SCochain (barSimplicialSet G) R N}
    (hφinv : IsGInvariantSCochain (barFreeGAction G) φ) (hφcoc : sCobdry φ = 0)
    (b : C.Basis N) :
    evalSCochain φ (F.toFun N (lift.gen N le_rfl b)) = evalSCochain φ (phiGen C N b) := by
  have hzero : ∀ c : SChain (barSimplicialSet G) R (N + 1),
      evalSCochain φ (sBdry (barSimplicialSet G) R c) = 0 := by
    intro c
    rw [← evalSCochain_sCobdry, hφcoc]
    refine Finsupp.induction_linear c (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [evalSCochain_add, h₁, h₂, add_zero])
      (fun _ _ ↦ by rw [evalSCochain_single, Pi.zero_apply, mul_zero])
  apply sub_eq_zero.mp
  rw [← evalSCochain_sub]
  cases N with
  | zero =>
    rw [← sBdry_barHomotopyGen_zero C lift F b]
    exact hzero _
  | succ m =>
    rw [← sBdry_barHomotopyGen_succ C lift F m le_rfl b, evalSCochain_add, hzero,
      evalSCochain_extendSChain_bdryGen_eq_zero C hφinv, add_zero]

/-- If `pullbackSCochain Ψ φ = sCobdry H` on `Y` for a `G`-invariant `H`, then `φ` vanishes on
every degree-`(m + 1)` generator `phiGen C (m + 1) b`. -/
theorem evalSCochain_phiGen_eq_zero_of_pullback_coboundary {G : Type} [AddCommGroup G]
    {X Y : SemiSimplicialSet} {R : Type} [CommRing R] (C : FreeGComplex G R)
    {aX : FreeGAction G X} {aY : FreeGAction G Y} {m : ℕ}
    (lift : ChainLift C aX (m + 1)) (S : EquivChainMap (R := R) aX aY)
    (Ψ : EquivSemiSimplicialMap aY (barFreeGAction G))
    {φ : SCochain (barSimplicialSet G) R (m + 1)}
    (hφinv : IsGInvariantSCochain (barFreeGAction G) φ) (hφcoc : sCobdry φ = 0)
    {H : SCochain Y R m} (hHinv : IsGInvariantSCochain aY H)
    (hcob : pullbackSCochain Ψ.toSemiSimplicialMap φ = sCobdry H) (b : C.Basis (m + 1)) :
    evalSCochain φ (phiGen C (m + 1) b) = 0 := by
  let F : EquivChainMap (R := R) aX (barFreeGAction G) := (EquivChainMap.ofEquivMap Ψ).comp S
  rw [← evalSCochain_F_lift_eq_phiGen C lift F hφinv hφcoc b]
  change evalSCochain φ (pushforwardSChain Ψ.toSemiSimplicialMap
    (S.toFun (m + 1) (lift.gen (m + 1) le_rfl b))) = 0
  rw [← evalSCochain_pullback, hcob, evalSCochain_sCobdry, S.map_bdry, lift.bdry_eq,
    equivChainMap_extendSChain]
  exact evalSCochain_extendSChain_bdryGen_eq_zero C hHinv _ b

/-! ### 4. Coordinate Evaluations of `barCocycleOne` and `barBocksteinTwo` -/

/-- Evaluating `barCocycleOne p ν α` on the `r`-th degree-1 basis generator of `elemAbRes p ν`
recovers `α r`. -/
theorem evalSCochain_barCocycleOne_phiGen (p ν : ℕ) [Fact p.Prime] (α : Fin ν → ZMod p)
    (r : Fin ν) :
    evalSCochain (barCocycleOne p ν α)
      (phiGen (elemAbRes p ν) 1 (elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp))) = α r := by
  classical
  change evalSCochain (barCocycleOne p ν α)
    (barContract (Fin ν → ZMod p) (ZMod p)
      (extendSChain (barFreeGAction (Fin ν → ZMod p)) (phiGen (elemAbRes p ν) 0)
        ((elemAbRes p ν).bdryGen (elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp))))) = α r
  rw [elemAbRes_bdryGen_single_one p ν r, extendSChain_sub, extendSChain_single,
    extendSChain_single]
  change evalSCochain (barCocycleOne p ν α)
    (barContract (Fin ν → ZMod p) (ZMod p)
      ((1 : ZMod p) • actSChain (barFreeGAction (Fin ν → ZMod p)) (Pi.single r 1)
          (Finsupp.single (barZeroVertex (Fin ν → ZMod p)) 1) -
        (1 : ZMod p) • actSChain (barFreeGAction (Fin ν → ZMod p)) 0
          (Finsupp.single (barZeroVertex (Fin ν → ZMod p)) 1))) = α r
  rw [one_smul, one_smul, actSChain_single, actSChain_single, sub_eq_add_neg,
    barContract_add, ← neg_one_smul (ZMod p), barContract_smul, barContract_single,
    barContract_single, evalSCochain_add, evalSCochain_smul, evalSCochain_single,
    evalSCochain_single]
  have h1 : barCocycleOne p ν α
      (barCone (Fin ν → ZMod p)
        ((barFreeGAction (Fin ν → ZMod p)).act (Pi.single r 1)
          (barZeroVertex (Fin ν → ZMod p)))) = α r := by
    change zmodDot α (((Pi.single r 1) + 0) - 0) = α r
    simp [zmodDot_single_right]
  have h0 : barCocycleOne p ν α
      (barCone (Fin ν → ZMod p)
        ((barFreeGAction (Fin ν → ZMod p)).act 0 (barZeroVertex (Fin ν → ZMod p)))) = 0 := by
    change zmodDot α ((0 + 0) - 0) = 0
    simp
  rw [h1, h0]
  ring

private theorem sum_extendSChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] {Basis : ℕ → Type} (aX : FreeGAction G X) {n m : ℕ}
    (f : Basis n → SChain X R m) {ι : Type*} (s : Finset ι) (g : ι → (G × Basis n) →₀ R) :
    extendSChain aX f (∑ i ∈ s, g i) = ∑ i ∈ s, extendSChain aX f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, extendSChain_add, ih, Finset.sum_insert ha]

private theorem sum_barContract (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SChain (barSimplicialSet G) R q) :
    barContract G R (∑ i ∈ s, f i) = ∑ i ∈ s, barContract G R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, barContract_add, ih, Finset.sum_insert ha]

private theorem sum_evalSCochain {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) {ι : Type*} (s : Finset ι) (f : ι → SChain X R q) :
    evalSCochain φ (∑ i ∈ s, f i) = ∑ i ∈ s, evalSCochain φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, evalSCochain_add, ih, Finset.sum_insert ha]

/-- Evaluating `barBocksteinTwo p ν α` on the `r`-th degree-2 basis generator of `elemAbRes p ν`
recovers `α r`. -/
theorem evalSCochain_barBocksteinTwo_phiGen (p ν : ℕ) [Fact p.Prime] (α : Fin ν → ZMod p)
    (r : Fin ν) :
    evalSCochain (barBocksteinTwo p ν α)
      (phiGen (elemAbRes p ν) 2 (elemAbBasis p ν (n := 2) (Pi.single r 2) (by simp))) = α r := by
  classical
  have h1form : phiGen (elemAbRes p ν) 1
      (elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp)) =
      Finsupp.single (barCone (Fin ν → ZMod p)
        ((barFreeGAction (Fin ν → ZMod p)).act (Pi.single r 1)
          (barZeroVertex (Fin ν → ZMod p)))) 1 -
      Finsupp.single (barCone (Fin ν → ZMod p)
        ((barFreeGAction (Fin ν → ZMod p)).act 0 (barZeroVertex (Fin ν → ZMod p)))) 1 := by
    change barContract (Fin ν → ZMod p) (ZMod p)
      (extendSChain (barFreeGAction (Fin ν → ZMod p)) (phiGen (elemAbRes p ν) 0)
        ((elemAbRes p ν).bdryGen (elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp)))) = _
    rw [elemAbRes_bdryGen_single_one p ν r, extendSChain_sub, extendSChain_single,
      extendSChain_single]
    change barContract (Fin ν → ZMod p) (ZMod p)
      ((1 : ZMod p) • actSChain (barFreeGAction (Fin ν → ZMod p)) (Pi.single r 1)
          (Finsupp.single (barZeroVertex (Fin ν → ZMod p)) 1) -
        (1 : ZMod p) • actSChain (barFreeGAction (Fin ν → ZMod p)) 0
          (Finsupp.single (barZeroVertex (Fin ν → ZMod p)) 1)) = _
    rw [one_smul, one_smul, actSChain_single, actSChain_single, sub_eq_add_neg,
      barContract_add, ← neg_one_smul (ZMod p), barContract_smul, barContract_single,
      barContract_single, neg_one_smul, ← sub_eq_add_neg]
  change evalSCochain (barBocksteinTwo p ν α)
    (barContract (Fin ν → ZMod p) (ZMod p)
      (extendSChain (barFreeGAction (Fin ν → ZMod p)) (phiGen (elemAbRes p ν) 1)
        ((elemAbRes p ν).bdryGen (elemAbBasis p ν (n := 2) (Pi.single r 2) (by simp))))) = α r
  rw [elemAbRes_bdryGen_single_two p ν r, sum_extendSChain, sum_barContract, sum_evalSCochain]
  have hterm : ∀ a : ZMod p,
      evalSCochain (barBocksteinTwo p ν α)
        (barContract (Fin ν → ZMod p) (ZMod p)
          (extendSChain (barFreeGAction (Fin ν → ZMod p)) (phiGen (elemAbRes p ν) 1)
            (Finsupp.single (Pi.single r a,
              elemAbBasis p ν (n := 1) (Pi.single r 1) (by simp)) 1))) =
      ((((α r * a).val + (α r).val) / p : ℕ) : ZMod p) := by
    intro a
    rw [extendSChain_single, one_smul, h1form, sub_eq_add_neg, actSChain_add,
      ← neg_one_smul (ZMod p), actSChain_smul, actSChain_single, actSChain_single,
      barContract_add, barContract_smul, barContract_single, barContract_single,
      evalSCochain_add, evalSCochain_smul, evalSCochain_single, evalSCochain_single]
    have hb1 : barBocksteinTwo p ν α
        (barCone (Fin ν → ZMod p)
          ((barFreeGAction (Fin ν → ZMod p)).act (Pi.single r a)
            (barCone (Fin ν → ZMod p)
              ((barFreeGAction (Fin ν → ZMod p)).act (Pi.single r 1)
                (barZeroVertex (Fin ν → ZMod p)))))) =
        ((((α r * a).val + (α r).val) / p : ℕ) : ZMod p) := by
      rw [barBocksteinTwo_barCone_act, zmodDot_single_right, zmodDot_single_right, mul_one]
    have hb0 : barBocksteinTwo p ν α
        (barCone (Fin ν → ZMod p)
          ((barFreeGAction (Fin ν → ZMod p)).act (Pi.single r a)
            (barCone (Fin ν → ZMod p)
              ((barFreeGAction (Fin ν → ZMod p)).act 0
                (barZeroVertex (Fin ν → ZMod p)))))) = 0 := by
      rw [barBocksteinTwo_barCone_act, zmodDot_zero_right, ZMod.val_zero, add_zero,
        Nat.div_eq_of_lt (ZMod.val_lt _), Nat.cast_zero]
    rw [hb1, hb0]
    ring
  simp_rw [hterm]
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsumZ :
      (p : ℤ) * (∑ a : ZMod p, ((((α r * a).val + (α r).val) / p : ℕ) : ℤ)) =
      (p : ℤ) * ((α r).val : ℤ) := by
    rw [Finset.mul_sum]
    have hc : ∀ a : ZMod p,
        (p : ℤ) * ((((α r * a).val + (α r).val) / p : ℕ) : ℤ) =
        ((α r * a).val : ℤ) + ((α r).val : ℤ) - ((α r * (a + 1)).val : ℤ) := by
      intro a
      have := int_mul_zmod_carry (α r * a) (α r)
      have hmul : α r * a + α r = α r * (a + 1) := by ring
      rw [hmul] at this
      exact this
    simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hshift : (∑ a : ZMod p, ((α r * (a + 1)).val : ℤ)) =
        ∑ a : ZMod p, ((α r * a).val : ℤ) := by
      refine Finset.sum_bij (fun a _ ↦ a + 1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun b _ ↦ ⟨b - 1, Finset.mem_univ _, sub_add_cancel b 1⟩) (fun _ _ ↦ rfl)
    rw [hshift]
    ring
  have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hint : (∑ a : ZMod p, ((((α r * a).val + (α r).val) / p : ℕ) : ℤ)) = ((α r).val : ℤ) :=
    mul_left_cancel₀ hpZ hsumZ
  have hcast := congrArg (Int.cast (R := ZMod p)) hint
  simp only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
  exact hcast

/-! ### 5. Multiplicative `MvPolynomial` Invariants and Cup-Product Obstructions -/

private theorem basis_eval_congr {G : Type} [AddCommGroup G] {R : Type} [CommRing R]
    (C : FreeGComplex G R) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {φ₁ : SCochain (barSimplicialSet G) R n₁} {φ₂ : SCochain (barSimplicialSet G) R n₂}
    (hφ : HEq φ₁ φ₂) {b₁ : C.Basis n₁} {b₂ : C.Basis n₂} (hb : HEq b₁ b₂) :
    evalSCochain φ₁ (phiGen C n₁ b₁) = evalSCochain φ₂ (phiGen C n₂ b₂) := by
  subst hn; subst hφ; subst hb; rfl

private theorem elemAbBasis_congr (p : ℕ) [Fact p.Prime] {ν n₁ n₂ : ℕ}
    {d₁ d₂ : Fin ν → ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    (h₁ : ∑ r, d₁ r = n₁) (h₂ : ∑ r, d₂ r = n₂) :
    HEq (elemAbBasis p ν d₁ h₁) (elemAbBasis p ν d₂ h₂) := by
  subst hd; subst hn; rfl

private theorem eqRec_basis_heq {B : ℕ → Type} {n m : ℕ} (h : n = m) (x : B n) :
    HEq (h ▸ x) x := by
  subst h; rfl

private noncomputable def toPolyScaled (p : ℕ) [Fact p.Prime] (s : ℕ) {ν k : ℕ}
    (φ : SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) (s * k)) :
    MvPolynomial (Fin ν) (ZMod p) :=
  ∑ d ∈ (Finset.univ : Finset (Fin ν → Fin (k + 1))).filter
      (fun d ↦ ∑ r, s * (d r).val = s * k),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun r ↦ (d r).val))
      (if hd : ∑ r, s * (d r).val = s * k then
        evalSCochain φ (phiGen (elemAbRes p ν) (s * k)
          (elemAbBasis p ν (fun r ↦ s * (d r).val) hd))
       else 0)

private theorem coeff_toPolyScaled (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) {ν k : ℕ}
    (φ : SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) (s * k)) (e : Fin ν →₀ ℕ) :
    (toPolyScaled p s φ).coeff e =
      if he : ∑ r : Fin ν, s * e r = s * k then
        evalSCochain φ (phiGen (elemAbRes p ν) (s * k) (elemAbBasis p ν (fun r ↦ s * e r) he))
      else 0 := by
  unfold toPolyScaled
  rw [MvPolynomial.coeff_sum]
  by_cases he : ∑ r : Fin ν, s * e r = s * k
  · rw [dite_eq_left he]
    have hsumk : ∑ r : Fin ν, e r = k := by
      have hmul : s * ∑ r : Fin ν, e r = s * k := by rw [Finset.mul_sum]; exact he
      exact Nat.eq_of_mul_eq_mul_left hs hmul
    let d₀ : Fin ν → Fin (k + 1) := fun r ↦
      ⟨e r, by
        have hle : e r ≤ ∑ i : Fin ν, e i :=
          Finset.single_le_sum (f := fun i ↦ e i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        omega⟩
    have hd₀_sum : ∑ r : Fin ν, s * (d₀ r).val = s * k := he
    have hd₀_mem : d₀ ∈ (Finset.univ : Finset (Fin ν → Fin (k + 1))).filter
        (fun d ↦ ∑ r, s * (d r).val = s * k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀_sum⟩
    have hd₀_eq : Finsupp.equivFunOnFinite.symm (fun r ↦ (d₀ r).val) = e := by
      ext r; rfl
    rw [Finset.sum_eq_single d₀]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left hd₀_eq, dite_eq_left hd₀_sum]
    · intro d _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hne
      funext r
      apply Fin.ext
      have := DFunLike.congr_fun heq r
      simpa [d₀] using this
    · intro hnot; exact absurd hd₀_mem hnot
  · rw [dite_eq_right he]
    apply Finset.sum_eq_zero
    intro d hd
    have hds : ∑ r : Fin ν, s * (d r).val = s * k := (Finset.mem_filter.mp hd).2
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    apply he
    have : (fun r ↦ s * e r) = (fun r ↦ s * (d r).val) := by
      funext r
      have := DFunLike.congr_fun heq.symm r
      simpa using congrArg (s * ·) this
    rw [this]
    exact hds

private theorem toPolyScaled_sCup (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) {ν a b c : ℕ}
    (hc : s * a + s * b = s * c)
    (hdiag : ∀ (e : Fin ν →₀ ℕ) (he : ∑ r : Fin ν, s * e r = s * c)
      (F : ∀ {u v : ℕ}, (elemAbRes p ν).Basis u → (elemAbRes p ν).Basis v → ZMod p),
      ((elemAbRes p ν).diagGen (elemAbBasis p ν (fun r ↦ s * e r) he)).sum
        (fun x r ↦ r * F x.b₁ x.b₂) =
      ∑ x ∈ Finset.antidiagonal e,
        F (elemAbBasis p ν (fun r ↦ s * x.1 r) rfl) (elemAbBasis p ν (fun r ↦ s * x.2 r) rfl))
    {φ : SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) (s * a)}
    {ψ : SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) (s * b)}
    (hφinv : IsGInvariantSCochain (barFreeGAction (Fin ν → ZMod p)) φ)
    (hψinv : IsGInvariantSCochain (barFreeGAction (Fin ν → ZMod p)) ψ)
    (hφcoc : sCobdry φ = 0) (hψcoc : sCobdry ψ = 0) :
    toPolyScaled p s (sCup hc φ ψ) = toPolyScaled p s φ * toPolyScaled p s ψ := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coeff_toPolyScaled p s hs, MvPolynomial.coeff_mul]
  by_cases he : ∑ r : Fin ν, s * e r = s * c
  · rw [dite_eq_left he, evalSCochain_sCup_phiGen (elemAbRes p ν) hc hφinv hψinv hφcoc hψcoc,
      evalPair_pairPhiC_of_inv (elemAbRes p ν) hc hφinv hψinv]
    let F : ∀ {u v : ℕ}, (elemAbRes p ν).Basis u → (elemAbRes p ν).Basis v → ZMod p :=
      fun {u v} b₁ b₂ ↦
        if hu : u = s * a then
          if hv : v = s * b then
            evalSCochain φ (phiGen (elemAbRes p ν) (s * a) (hu ▸ b₁)) *
              evalSCochain ψ (phiGen (elemAbRes p ν) (s * b) (hv ▸ b₂))
          else 0
        else 0
    rw [hdiag e he F]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_toPolyScaled p s hs, coeff_toPolyScaled p s hs]
    dsimp only [F]
    by_cases h1 : ∑ r : Fin ν, s * x.1 r = s * a
    · rw [dite_eq_left h1, dite_eq_left h1]
      by_cases h2 : ∑ r : Fin ν, s * x.2 r = s * b
      · rw [dite_eq_left h2, dite_eq_left h2]
        congr 1
        · exact basis_eval_congr (elemAbRes p ν) rfl HEq.rfl
            ((eqRec_basis_heq h1 _).trans (elemAbBasis_congr p rfl h1 rfl h1))
        · exact basis_eval_congr (elemAbRes p ν) rfl HEq.rfl
            ((eqRec_basis_heq h2 _).trans (elemAbBasis_congr p rfl h2 rfl h2))
      · rw [dite_eq_right h2, dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, dite_eq_right h1, zero_mul]
  · rw [dite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hadd : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
    have hsum : (∑ r : Fin ν, s * x.1 r) + (∑ r : Fin ν, s * x.2 r) = ∑ r : Fin ν, s * e r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : x.1 r + x.2 r = e r := by simpa using DFunLike.congr_fun hadd r
      rw [← mul_add, hr]
    rw [coeff_toPolyScaled p s hs, coeff_toPolyScaled p s hs]
    by_cases h1 : ∑ r : Fin ν, s * x.1 r = s * a
    · have h2 : ∑ r : Fin ν, s * x.2 r ≠ s * b := by omega
      rw [dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]

private theorem toPolyScaled_sCupPow_zero_ne_zero (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s)
    {ν : ℕ} (φs : Fin 0 → SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) s) :
    toPolyScaled p s (sCupPow s φs) ≠ 0 := by
  intro hzero
  have hc := congrArg (fun q : MvPolynomial (Fin ν) (ZMod p) ↦ q.coeff (0 : Fin ν →₀ ℕ)) hzero
  rw [coeff_toPolyScaled p s hs] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hsum : ∑ _ : Fin ν, s * 0 = s * 0 := by simp
  rw [dite_eq_left hsum] at hc
  have h1 : evalSCochain (sCupPow s φs)
      (phiGen (elemAbRes p ν) (s * 0)
        (elemAbBasis p ν (fun _ ↦ s * 0) hsum)) = 1 := by
    have h0 : s * 0 = 0 := Nat.mul_zero s
    have hev : evalSCochain (sCupPow s φs)
        (phiGen (elemAbRes p ν) (s * 0)
          (elemAbBasis p ν (fun _ ↦ s * 0) hsum)) =
        evalSCochain (fun _ ↦ (1 : ZMod p)) (phiGen (elemAbRes p ν) 0 (elemAbRes p ν).b0) := by
      refine basis_eval_congr (elemAbRes p ν) rfl HEq.rfl ?_
      have hfun : (fun _ : Fin ν ↦ s * 0) = fun _ ↦ 0 := by funext r; simp
      exact (elemAbBasis_congr p hfun rfl hsum (by simp)).trans
        (heq_of_eq (elemAbBasis_zero p ν))
    rw [hev]
    change evalSCochain (fun _ ↦ (1 : ZMod p)) (Finsupp.single (barZeroVertex _) 1) = 1
    rw [evalSCochain_single, mul_one]
  exact one_ne_zero (h1.symm.trans hc)

private theorem toPolyScaled_one_barCocycleOne_ne_zero {ν : ℕ} {α : Fin ν → ZMod 2} (hα : α ≠ 0) :
    toPolyScaled 2 1 (k := 1) (barCocycleOne 2 ν α) ≠ 0 := by
  classical
  have ⟨r, hr⟩ : ∃ r : Fin ν, α r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hα (funext hall)
  intro hzero
  have hc := congrArg (fun q : MvPolynomial (Fin ν) (ZMod 2) ↦ q.coeff (Finsupp.single r 1)) hzero
  rw [coeff_toPolyScaled 2 1 Nat.one_pos] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hsum : ∑ i : Fin ν, 1 * (Finsupp.single r 1 : Fin ν →₀ ℕ) i = 1 * 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hne; simp [Finsupp.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [dite_eq_left hsum] at hc
  have hfun : (fun i : Fin ν ↦ 1 * (Finsupp.single r 1 : Fin ν →₀ ℕ) i) = Pi.single r 1 := by
    funext i
    by_cases hi : i = r
    · subst hi; simp
    · simp [Finsupp.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
  have heval : evalSCochain (barCocycleOne 2 ν α)
      (phiGen (elemAbRes 2 ν) (1 * 1)
        (elemAbBasis 2 ν (fun i ↦ 1 * (Finsupp.single r 1 : Fin ν →₀ ℕ) i) hsum)) = α r := by
    rw [← evalSCochain_barCocycleOne_phiGen 2 ν α r]
    exact basis_eval_congr (elemAbRes 2 ν) rfl HEq.rfl
      (elemAbBasis_congr 2 hfun rfl hsum (by simp))
  rw [heval] at hc
  exact hr hc

private theorem toPolyScaled_two_barBocksteinTwo_ne_zero (p : ℕ) [Fact p.Prime] {ν : ℕ}
    {α : Fin ν → ZMod p} (hα : α ≠ 0) :
    toPolyScaled p 2 (k := 1) (barBocksteinTwo p ν α) ≠ 0 := by
  classical
  have ⟨r, hr⟩ : ∃ r : Fin ν, α r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hα (funext hall)
  intro hzero
  have hc := congrArg (fun q : MvPolynomial (Fin ν) (ZMod p) ↦ q.coeff (Finsupp.single r 1)) hzero
  rw [coeff_toPolyScaled p 2 (by omega)] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hsum : ∑ i : Fin ν, 2 * (Finsupp.single r 1 : Fin ν →₀ ℕ) i = 2 * 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hne; simp [Finsupp.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [dite_eq_left hsum] at hc
  have hfun : (fun i : Fin ν ↦ 2 * (Finsupp.single r 1 : Fin ν →₀ ℕ) i) = Pi.single r 2 := by
    funext i
    by_cases hi : i = r
    · subst hi; simp
    · simp [Finsupp.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
  have heval : evalSCochain (barBocksteinTwo p ν α)
      (phiGen (elemAbRes p ν) (2 * 1)
        (elemAbBasis p ν (fun i ↦ 2 * (Finsupp.single r 1 : Fin ν →₀ ℕ) i) hsum)) = α r := by
    rw [← evalSCochain_barBocksteinTwo_phiGen p ν α r]
    exact basis_eval_congr (elemAbRes p ν) rfl HEq.rfl
      (elemAbBasis_congr p hfun rfl hsum (by simp))
  rw [heval] at hc
  exact hr hc

private theorem toPoly2_sCupPow_ne_zero {ν : ℕ} :
    ∀ {m : ℕ} (α : Fin m → (Fin ν → ZMod 2)), (∀ j, α j ≠ 0) →
      toPolyScaled 2 1 (sCupPow 1 (fun j ↦ barCocycleOne 2 ν (α j))) ≠ 0
  | 0, α, _ => toPolyScaled_sCupPow_zero_ne_zero 2 1 Nat.one_pos _
  | m + 1, α, hα => by
    have hstep : sCupPow 1 (fun j ↦ barCocycleOne 2 ν (α j)) =
        sCup rfl (sCupPow 1 (fun j : Fin m ↦ barCocycleOne 2 ν (α j.castSucc)))
          (barCocycleOne 2 ν (α (Fin.last m))) := rfl
    have hdiag : ∀ (e : Fin ν →₀ ℕ) (he : ∑ r : Fin ν, 1 * e r = 1 * (m + 1))
        (F : ∀ {u v : ℕ}, (elemAbRes 2 ν).Basis u → (elemAbRes 2 ν).Basis v → ZMod 2),
        ((elemAbRes 2 ν).diagGen (elemAbBasis 2 ν (fun r ↦ 1 * e r) he)).sum
          (fun x r ↦ r * F x.b₁ x.b₂) =
        ∑ x ∈ Finset.antidiagonal e,
          F (elemAbBasis 2 ν (fun r ↦ 1 * x.1 r) rfl)
            (elemAbBasis 2 ν (fun r ↦ 1 * x.2 r) rfl) := by
      intro e he F
      have he' : ∑ r : Fin ν, e r = 1 * (m + 1) := by simpa only [one_mul] using he
      have hL : elemAbBasis 2 ν (fun r ↦ 1 * e r) he = elemAbBasis 2 ν (fun r ↦ e r) he' :=
        eq_of_heq (elemAbBasis_congr 2 (funext fun r ↦ one_mul (e r)) rfl he he')
      rw [hL, elemAb_diag_eval_two ν e he' F]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : ∑ r : Fin ν, x.1 r = ∑ r : Fin ν, 1 * x.1 r := by simp only [one_mul]
      have h2 : ∑ r : Fin ν, x.2 r = ∑ r : Fin ν, 1 * x.2 r := by simp only [one_mul]
      have hF : ∀ {u₁ u₂ v₁ v₂ : ℕ} (hu : u₁ = u₂) (hv : v₁ = v₂)
          {a₁ : (elemAbRes 2 ν).Basis u₁} {a₂ : (elemAbRes 2 ν).Basis u₂}
          {b₁ : (elemAbRes 2 ν).Basis v₁} {b₂ : (elemAbRes 2 ν).Basis v₂},
          HEq a₁ a₂ → HEq b₁ b₂ → F a₁ b₁ = F a₂ b₂ := by
        intro _ _ _ _ hu hv _ _ _ _ ha hb; subst hu; subst hv; subst ha; subst hb; rfl
      exact hF h1 h2
        (elemAbBasis_congr 2 (funext fun r ↦ (one_mul (x.1 r)).symm) h1 rfl rfl)
        (elemAbBasis_congr 2 (funext fun r ↦ (one_mul (x.2 r)).symm) h2 rfl rfl)
    rw [hstep, toPolyScaled_sCup 2 1 Nat.one_pos (a := m) (b := 1) (c := m + 1) rfl hdiag
      (isGInvariant_sCupPow 1 fun j ↦ isGInvariant_barCocycleOne 2 ν (α j.castSucc))
      (isGInvariant_barCocycleOne 2 ν (α (Fin.last m)))
      (sCobdry_sCupPow_of_cocycles 1 fun j ↦ sCobdry_barCocycleOne 2 ν (α j.castSucc))
      (sCobdry_barCocycleOne 2 ν (α (Fin.last m)))]
    exact mul_ne_zero
      (toPoly2_sCupPow_ne_zero (fun j ↦ α j.castSucc) (fun j ↦ hα j.castSucc))
      (toPolyScaled_one_barCocycleOne_ne_zero (hα (Fin.last m)))

private theorem toPolyOdd_sCupPow_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {ν : ℕ} :
    ∀ {m : ℕ} (α : Fin m → (Fin ν → ZMod p)), (∀ j, α j ≠ 0) →
      toPolyScaled p 2 (sCupPow 2 (fun j ↦ barBocksteinTwo p ν (α j))) ≠ 0
  | 0, α, _ => toPolyScaled_sCupPow_zero_ne_zero p 2 (by omega) _
  | m + 1, α, hα => by
    have hstep : sCupPow 2 (fun j ↦ barBocksteinTwo p ν (α j)) =
        sCup rfl (sCupPow 2 (fun j : Fin m ↦ barBocksteinTwo p ν (α j.castSucc)))
          (barBocksteinTwo p ν (α (Fin.last m))) := rfl
    rw [hstep, toPolyScaled_sCup p 2 (by omega) (a := m) (b := 1) (c := m + 1) rfl
      (fun e he F ↦ elemAb_diag_eval_even p hp ν e he F)
      (isGInvariant_sCupPow 2 fun j ↦ isGInvariant_barBocksteinTwo p ν (α j.castSucc))
      (isGInvariant_barBocksteinTwo p ν (α (Fin.last m)))
      (sCobdry_sCupPow_of_cocycles 2 fun j ↦ sCobdry_barBocksteinTwo p ν (α j.castSucc))
      (sCobdry_barBocksteinTwo p ν (α (Fin.last m)))]
    exact mul_ne_zero
      (toPolyOdd_sCupPow_ne_zero p hp (fun j ↦ α j.castSucc) (fun j ↦ hα j.castSucc))
      (toPolyScaled_two_barBocksteinTwo_ne_zero p (hα (Fin.last m)))

/-! ### 6. Main Cohomological Obstruction Theorems -/

/-- **Cohomological obstruction (`p = 2`)**: if `X` is acyclic below degree `m + 1`, then for any
nonzero functionals `α : Fin (m + 1) → (Fin ν → ZMod 2)`, any equivariant chain map `S : X → Y`,
and any equivariant classifying map `Ψ : Y → EG`, the pulled-back cup product of `barCocycleOne`
cannot be the coboundary of a `G`-invariant `m`-cochain on `Y`. -/
theorem not_coboundary_pullback_sCupPow_two {ν m : ℕ} {X Y : SemiSimplicialSet}
    {aX : FreeGAction (Fin ν → ZMod 2) X} {aY : FreeGAction (Fin ν → ZMod 2) Y}
    (x0 : X.Simplex 0)
    (hEx0 : ∀ c : SChain X (ZMod 2) 0, sAug X (ZMod 2) c = 0 →
      ∃ d : SChain X (ZMod 2) 1, sBdry X (ZMod 2) d = c)
    (hExS : ∀ q : ℕ, q + 1 < m + 1 → ∀ c : SChain X (ZMod 2) (q + 1), sBdry X (ZMod 2) c = 0 →
      ∃ d : SChain X (ZMod 2) (q + 2), sBdry X (ZMod 2) d = c)
    (S : EquivChainMap (R := ZMod 2) aX aY)
    (Ψ : EquivSemiSimplicialMap aY (barFreeGAction (Fin ν → ZMod 2)))
    (α : Fin (m + 1) → (Fin ν → ZMod 2)) (hα : ∀ j, α j ≠ 0)
    (H : SCochain Y (ZMod 2) (1 * m + 0)) (hHinv : IsGInvariantSCochain aY H) :
    pullbackSCochain Ψ.toSemiSimplicialMap
      (sCupPow 1 (fun j ↦ barCocycleOne 2 ν (α j))) ≠ sCobdry H := by
  intro hcob
  obtain ⟨lift⟩ := exists_chainLift (elemAbRes 2 ν) aX x0 (m + 1) (fun _ ↦ hEx0) hExS
  have hinv := isGInvariant_sCupPow 1 fun j ↦ isGInvariant_barCocycleOne 2 ν (α j)
  have hcoc := sCobdry_sCupPow_of_cocycles 1 fun j ↦ sCobdry_barCocycleOne 2 ν (α j)
  have hpoly : toPolyScaled 2 1 (sCupPow 1 (fun j ↦ barCocycleOne 2 ν (α j))) = 0 := by
    apply MvPolynomial.ext
    intro e
    rw [coeff_toPolyScaled 2 1 Nat.one_pos]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases he : ∑ r : Fin ν, 1 * e r = 1 * (m + 1)
    · rw [dite_eq_left he]
      have hdeg : 1 * m + 0 = m := by omega
      exact evalSCochain_phiGen_eq_zero_of_pullback_coboundary (elemAbRes 2 ν)
        (m := 1 * m + 0) (hdeg.symm ▸ lift) S Ψ hinv hcoc hHinv hcob
        (elemAbBasis 2 ν (fun r ↦ 1 * e r) he)
    · rw [dite_eq_right he]
  exact toPoly2_sCupPow_ne_zero α hα hpoly

/-- **Cohomological obstruction (odd prime `p`)**: if `X` is acyclic below degree `2 * (m + 1)`,
then for any nonzero functionals `α : Fin (m + 1) → (Fin ν → ZMod p)`, any equivariant chain map
`S : X → Y`, and any equivariant classifying map `Ψ : Y → EG`, the pulled-back cup product of
`barBocksteinTwo` cannot be the coboundary of a `G`-invariant `(2 * m + 1)`-cochain on `Y`. -/
theorem not_coboundary_pullback_sCupPow_odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {ν m : ℕ}
    {X Y : SemiSimplicialSet}
    {aX : FreeGAction (Fin ν → ZMod p) X} {aY : FreeGAction (Fin ν → ZMod p) Y}
    (x0 : X.Simplex 0)
    (hEx0 : ∀ c : SChain X (ZMod p) 0, sAug X (ZMod p) c = 0 →
      ∃ d : SChain X (ZMod p) 1, sBdry X (ZMod p) d = c)
    (hExS : ∀ q : ℕ, q + 1 < 2 * (m + 1) → ∀ c : SChain X (ZMod p) (q + 1),
      sBdry X (ZMod p) c = 0 → ∃ d : SChain X (ZMod p) (q + 2), sBdry X (ZMod p) d = c)
    (S : EquivChainMap (R := ZMod p) aX aY)
    (Ψ : EquivSemiSimplicialMap aY (barFreeGAction (Fin ν → ZMod p)))
    (α : Fin (m + 1) → (Fin ν → ZMod p)) (hα : ∀ j, α j ≠ 0)
    (H : SCochain Y (ZMod p) (2 * m + 1)) (hHinv : IsGInvariantSCochain aY H) :
    pullbackSCochain Ψ.toSemiSimplicialMap
      (sCupPow 2 (fun j ↦ barBocksteinTwo p ν (α j))) ≠ sCobdry H := by
  intro hcob
  obtain ⟨lift⟩ := exists_chainLift (elemAbRes p ν) aX x0 (2 * (m + 1)) (fun _ ↦ hEx0) hExS
  have hinv := isGInvariant_sCupPow 2 fun j ↦ isGInvariant_barBocksteinTwo p ν (α j)
  have hcoc := sCobdry_sCupPow_of_cocycles 2 fun j ↦ sCobdry_barBocksteinTwo p ν (α j)
  have hpoly : toPolyScaled p 2 (sCupPow 2 (fun j ↦ barBocksteinTwo p ν (α j))) = 0 := by
    apply MvPolynomial.ext
    intro e
    rw [coeff_toPolyScaled p 2 (by omega)]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases he : ∑ r : Fin ν, 2 * e r = 2 * (m + 1)
    · rw [dite_eq_left he]
      exact evalSCochain_phiGen_eq_zero_of_pullback_coboundary (elemAbRes p ν)
        (m := 2 * m + 1) lift S Ψ hinv hcoc hHinv hcob
        (elemAbBasis p ν (fun r ↦ 2 * e r) he)
    · rw [dite_eq_right he]
  exact toPolyOdd_sCupPow_ne_zero p hp α hα hpoly

end Papers.arxiv_2509_16802
