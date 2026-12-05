module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_2505_04816.Defs
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Prod
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Abelianization

import Mathlib.Topology.Separation.Connected

/-!
# Group Algebra Intersection Lemmas and $\mathrm{Sym}_2$-Equivariant Section

This module formalizes Subsection 3.2 of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`). Working in the multivariate
power-series models $S = \mathbb{Z}_p[[\eta_1, \dots, \eta_r, \xi_1, \xi_2]]$ and
$\mathbb{Q}_p[[\eta_1, \dots, \eta_r, \xi_1, \xi_2]]$ of $\mathbb{Z}_p[[H \times X]]$ and
$\mathbb{Q}_p[[H \times X]]$, we construct the $\mathrm{Sym}_2$-equivariant rational section
$\Psi = \frac{1}{2}(\Psi_1 + \Psi_2)$ left inverse to multiplication by
$\zeta = \xi_1 + \xi_2 + \xi_1\xi_2$, prove the intersection identities
$S(1 - \gamma) \cap S\zeta = S(1 - \gamma)\zeta$ and
$R(1 - \gamma) \cap (R\tau + R\zeta) = (R\tau + R\zeta)(1 - \gamma)$, and transport the latter
via the Iwasawa power-series coordinate isomorphism to $\mathbb{Z}_p[[X \times X]]$.

## Main declarations

* `Papers.arxiv_2505_04816.SSeries`, `Papers.arxiv_2505_04816.QSeries`,
  `Papers.arxiv_2505_04816.toQSeries`: multivariate power-series models of
  $\mathbb{Z}_p[[H \times X]]$ and $\mathbb{Q}_p[[H \times X]]$ and the canonical embedding.
* `Papers.arxiv_2505_04816.gammaSwap`, `Papers.arxiv_2505_04816.gammaAlgEquiv`,
  `Papers.arxiv_2505_04816.gammaQAlgEquiv`, `Papers.arxiv_2505_04816.zetaElem`: the
  $\mathrm{Sym}_2$-action swapping $\xi_1 \leftrightarrow \xi_2$ and fixing
  $\zeta = \xi_1 + \xi_2 + \xi_1\xi_2$.
* `Papers.arxiv_2505_04816.pi1`, `Papers.arxiv_2505_04816.pi2`,
  `Papers.arxiv_2505_04816.divZeta`, `Papers.arxiv_2505_04816.psi1`,
  `Papers.arxiv_2505_04816.psi2`, `Papers.arxiv_2505_04816.psi`: projections onto
  $S(1), S(2)$, left inverse to multiplication by $\zeta$, and the $\mathrm{Sym}_2$-equivariant
  section $\Psi$ satisfying `psi_mul_zeta` and `psi_gamma`.
* `Papers.arxiv_2505_04816.skew`, `Papers.arxiv_2505_04816.skewSym_inter_zeta`,
  `Papers.arxiv_2505_04816.mem_skewSym_inter_zeta_iff`: intersection identity
  $S(1 - \gamma) \cap S\zeta = S(1 - \gamma)\zeta$.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Subsection 3.2 `\label{finalsec}`,
  lines 723–820):
  - Lines 734–794: `SSeries`, `QSeries`, `zetaElem`, `pi1`, `pi2`, `divZeta`, `psi1`, `psi2`,
    `psi`, `psi_mul_zeta`, `psi_gamma`.
  - Lemma `\ref{SsandSzeta}` (lines 800–818, coordinate-permutation specialization on `SSeries`;
    see `SkewSymIntersections.lean` for the full arbitrary-action version
    `completedGroupAlgebra_skewSym_inter_zeta` and `IwasawaCoordinates.lean` /
    `SkewSymIntersections.lean` for Lemma `\ref{RsmeetDelta}`):
    `skewSym_inter_zeta`, `mem_skewSym_inter_zeta_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti
open scoped MvPowerSeries.WithPiTopology

namespace Papers.arxiv_2505_04816

/-! ### 1. Multivariate Power-Series Models and Swap Involution -/

/-- Multivariate power-series model `ℤ_p[[η₁, …, η_r, ξ₁, ξ₂]]` of `ℤ_p[[H × X]]` for a free
abelian pro-`p` group `H` of rank `r` and `X` of rank `2`. -/
abbrev SSeries (p r : ℕ) [Fact p.Prime] : Type := MvPowerSeries (Fin (r + 2)) ℤ_[p]

/-- Rational ambient power-series ring `ℚ_p[[η₁, …, η_r, ξ₁, ξ₂]]` of `ℚ_p[[H × X]]`. -/
abbrev QSeries (p r : ℕ) [Fact p.Prime] : Type := MvPowerSeries (Fin (r + 2)) ℚ_[p]

/-- Canonical ring homomorphism `SSeries p r →+* QSeries p r` induced by `ℤ_[p] →+* ℚ_[p]`. -/
noncomputable def toQSeries (p r : ℕ) [Fact p.Prime] : SSeries p r →+* QSeries p r :=
  MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p])

theorem toQSeries_def (p r : ℕ) [Fact p.Prime] (x : SSeries p r) :
    toQSeries p r x = MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) x := rfl

/-- The canonical embedding `toQSeries p r : SSeries p r →+* QSeries p r` is injective. -/
theorem toQSeries_injective (p r : ℕ) [Fact p.Prime] : Function.Injective (toQSeries p r) :=
  fun _ _ hab ↦ MvPowerSeries.ext fun d ↦
    IsFractionRing.injective ℤ_[p] ℚ_[p] (by simpa [toQSeries] using MvPowerSeries.ext_iff.mp hab d)

private lemma toQSeries_smul {p r : ℕ} [Fact p.Prime] (c : ℤ_[p]) (x : SSeries p r) :
    toQSeries p r (c • x) = (algebraMap ℤ_[p] ℚ_[p] c) • toQSeries p r x := by
  ext d; simp [toQSeries]

/-- Variable index in `Fin (r + 2)` for the `j`-th generator of `H`. -/
def idxH (r : ℕ) (j : Fin r) : Fin (r + 2) := Fin.castAdd 2 j

/-- Variable index in `Fin (r + 2)` for the first generator `ξ₁ = x₁ - 1` of `X`. -/
def idxX1 (r : ℕ) : Fin (r + 2) := (Fin.last r).castSucc

/-- Variable index in `Fin (r + 2)` for the second generator `ξ₂ = x₂ - 1` of `X`. -/
def idxX2 (r : ℕ) : Fin (r + 2) := Fin.last (r + 1)

/-- The two `X`-variable indices `idxX1 r` and `idxX2 r` in `Fin (r + 2)` are distinct. -/
theorem idxX1_ne_idxX2 (r : ℕ) : idxX1 r ≠ idxX2 r := fun h ↦ by
  have hv := congrArg Fin.val h; simp [idxX1, idxX2] at hv

private lemma finSumFinEquiv_inl_eq_idxH (r : ℕ) (j : Fin r) :
    finSumFinEquiv (Sum.inl j) = idxH r j := Fin.ext rfl

private lemma finSumFinEquiv_inr_zero_eq_idxX1 (r : ℕ) :
    finSumFinEquiv (Sum.inr (0 : Fin 2)) = idxX1 r := Fin.ext (by simp [idxX1])

private lemma finSumFinEquiv_inr_one_eq_idxX2 (r : ℕ) :
    finSumFinEquiv (Sum.inr (1 : Fin 2)) = idxX2 r := Fin.ext (by simp [idxX2])

/-- Permutation of `Fin (r + 2)` acting by `σH` on the first `r` variables and fixing the last
two variables. -/
def tauPerm {r : ℕ} (σH : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 2)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σH (Equiv.refl (Fin 2)))).trans finSumFinEquiv

/-- Permutation of `Fin (r + 2)` fixing the first `r` variables and swapping the last two. -/
def swapLastPerm (r : ℕ) : Equiv.Perm (Fin (r + 2)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.swap 0 1))).trans
    finSumFinEquiv

/-- Swap permutation on `Fin (r + 2)` acting by `σH` on the first `r` variables and swapping
`idxX1 r ↔ idxX2 r`. -/
def gammaSwap {r : ℕ} (σH : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 2)) :=
  (tauPerm σH).trans (swapLastPerm r)

@[simp]
theorem tauPerm_idxH {r : ℕ} (σH : Equiv.Perm (Fin r)) (j : Fin r) :
    tauPerm σH (idxH r j) = idxH r (σH j) := by
  simp only [tauPerm, ← finSumFinEquiv_inl_eq_idxH, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

@[simp]
theorem tauPerm_idxX1 {r : ℕ} (σH : Equiv.Perm (Fin r)) : tauPerm σH (idxX1 r) = idxX1 r := by
  simp only [tauPerm, ← finSumFinEquiv_inr_zero_eq_idxX1, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

@[simp]
theorem tauPerm_idxX2 {r : ℕ} (σH : Equiv.Perm (Fin r)) : tauPerm σH (idxX2 r) = idxX2 r := by
  simp only [tauPerm, ← finSumFinEquiv_inr_one_eq_idxX2, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

@[simp]
theorem swapLastPerm_idxH (r : ℕ) (j : Fin r) : swapLastPerm r (idxH r j) = idxH r j := by
  simp only [swapLastPerm, ← finSumFinEquiv_inl_eq_idxH, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]

@[simp]
theorem swapLastPerm_idxX1 (r : ℕ) : swapLastPerm r (idxX1 r) = idxX2 r := by
  rw [← finSumFinEquiv_inr_zero_eq_idxX1, ← finSumFinEquiv_inr_one_eq_idxX2]; simp [swapLastPerm]

@[simp]
theorem swapLastPerm_idxX2 (r : ℕ) : swapLastPerm r (idxX2 r) = idxX1 r := by
  rw [← finSumFinEquiv_inr_zero_eq_idxX1, ← finSumFinEquiv_inr_one_eq_idxX2]; simp [swapLastPerm]

@[simp]
theorem gammaSwap_idxH {r : ℕ} (σH : Equiv.Perm (Fin r)) (j : Fin r) :
    gammaSwap σH (idxH r j) = idxH r (σH j) := by simp [gammaSwap]

@[simp]
theorem gammaSwap_idxX1 {r : ℕ} (σH : Equiv.Perm (Fin r)) :
    gammaSwap σH (idxX1 r) = idxX2 r := by simp [gammaSwap]

@[simp]
theorem gammaSwap_idxX2 {r : ℕ} (σH : Equiv.Perm (Fin r)) :
    gammaSwap σH (idxX2 r) = idxX1 r := by simp [gammaSwap]

theorem swapLastPerm_involutive (r : ℕ) (i : Fin (r + 2)) :
    swapLastPerm r (swapLastPerm r i) = i := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with j | k
  · rw [finSumFinEquiv_inl_eq_idxH, swapLastPerm_idxH, swapLastPerm_idxH]
  · fin_cases k
    · change swapLastPerm r (swapLastPerm r (finSumFinEquiv (Sum.inr (0 : Fin 2)))) =
        finSumFinEquiv (Sum.inr (0 : Fin 2))
      rw [finSumFinEquiv_inr_zero_eq_idxX1, swapLastPerm_idxX1, swapLastPerm_idxX2]
    · change swapLastPerm r (swapLastPerm r (finSumFinEquiv (Sum.inr (1 : Fin 2)))) =
        finSumFinEquiv (Sum.inr (1 : Fin 2))
      rw [finSumFinEquiv_inr_one_eq_idxX2, swapLastPerm_idxX2, swapLastPerm_idxX1]

theorem gammaSwap_involutive {r : ℕ} {σH : Equiv.Perm (Fin r)} (hσ : ∀ j, σH (σH j) = j)
    (i : Fin (r + 2)) : gammaSwap σH (gammaSwap σH i) = i := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with j | k
  · rw [finSumFinEquiv_inl_eq_idxH, gammaSwap_idxH, gammaSwap_idxH, hσ]
  · fin_cases k
    · change gammaSwap σH (gammaSwap σH (finSumFinEquiv (Sum.inr (0 : Fin 2)))) =
        finSumFinEquiv (Sum.inr (0 : Fin 2))
      rw [finSumFinEquiv_inr_zero_eq_idxX1, gammaSwap_idxX1, gammaSwap_idxX2]
    · change gammaSwap σH (gammaSwap σH (finSumFinEquiv (Sum.inr (1 : Fin 2)))) =
        finSumFinEquiv (Sum.inr (1 : Fin 2))
      rw [finSumFinEquiv_inr_one_eq_idxX2, gammaSwap_idxX2, gammaSwap_idxX1]

private lemma renameEquiv_apply_eq {R : Type*} [CommRing R] {σ τ : Type*}
    (e : σ ≃ τ) (f : MvPowerSeries σ R) :
    MvPowerSeries.renameEquiv R e f = MvPowerSeries.rename e f := rfl

/-- Applying an involutive variable renaming twice is the identity. -/
theorem rename_involutive_apply {R : Type*} [CommRing R] {σ : Type*}
    {e : σ ≃ σ} (he : ∀ i, e (e i) = i) (f : MvPowerSeries σ R) :
    MvPowerSeries.rename e (MvPowerSeries.rename e f) = f := by
  have hcomp : (e : σ → σ) ∘ e = id := funext he
  rw [MvPowerSeries.rename_rename]; simp only [hcomp, MvPowerSeries.rename_id_apply]

/-- The `ℤ_p`-algebra automorphism of `SSeries p r` induced by `gammaSwap σH`. -/
noncomputable def gammaAlgEquiv {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) :
    SSeries p r ≃ₐ[ℤ_[p]] SSeries p r := MvPowerSeries.renameEquiv ℤ_[p] (gammaSwap σH)

theorem gammaAlgEquiv_def {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) :
    gammaAlgEquiv (p := p) σH = MvPowerSeries.renameEquiv ℤ_[p] (gammaSwap σH) := rfl

/-- The `ℚ_p`-algebra automorphism of `QSeries p r` induced by `gammaSwap σH`. -/
noncomputable def gammaQAlgEquiv {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) :
    QSeries p r ≃ₐ[ℚ_[p]] QSeries p r := MvPowerSeries.renameEquiv ℚ_[p] (gammaSwap σH)

/-- When `σH` is an involution on `Fin r`, `gammaAlgEquiv σH` is an involution on `SSeries p r`. -/
theorem gammaAlgEquiv_involutive {p r : ℕ} [Fact p.Prime] {σH : Equiv.Perm (Fin r)}
    (hσ : ∀ j, σH (σH j) = j) (f : SSeries p r) :
    gammaAlgEquiv σH (gammaAlgEquiv σH f) = f := rename_involutive_apply (gammaSwap_involutive hσ) f

/-- When `σH` is an involution on `Fin r`, `gammaQAlgEquiv σH` is an involution on `QSeries p r`. -/
theorem gammaQAlgEquiv_involutive {p r : ℕ} [Fact p.Prime] {σH : Equiv.Perm (Fin r)}
    (hσ : ∀ j, σH (σH j) = j) (f : QSeries p r) :
    gammaQAlgEquiv σH (gammaQAlgEquiv σH f) = f :=
  rename_involutive_apply (gammaSwap_involutive hσ) f

/-- `gammaAlgEquiv σH` commutes with the canonical embedding `toQSeries p r`. -/
theorem toQSeries_gammaAlgEquiv {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r))
    (f : SSeries p r) :
    toQSeries p r (gammaAlgEquiv σH f) = gammaQAlgEquiv σH (toQSeries p r f) := by
  rw [gammaAlgEquiv, gammaQAlgEquiv, renameEquiv_apply_eq, renameEquiv_apply_eq]
  exact (MvPowerSeries.rename_map (gammaSwap σH) (algebraMap ℤ_[p] ℚ_[p]) f).symm

/-- First `X`-coordinate `ξ₁ = x₁ - 1` in `SSeries p r`. -/
noncomputable def varXi1 (p r : ℕ) [Fact p.Prime] : SSeries p r := MvPowerSeries.X (idxX1 r)

theorem varXi1_def (p r : ℕ) [Fact p.Prime] : varXi1 p r = MvPowerSeries.X (idxX1 r) := rfl

/-- Second `X`-coordinate `ξ₂ = x₂ - 1` in `SSeries p r`. -/
noncomputable def varXi2 (p r : ℕ) [Fact p.Prime] : SSeries p r := MvPowerSeries.X (idxX2 r)

theorem varXi2_def (p r : ℕ) [Fact p.Prime] : varXi2 p r = MvPowerSeries.X (idxX2 r) := rfl

/-- The element `ζ = x₁ x₂ - 1 = ξ₁ + ξ₂ + ξ₁ ξ₂` in `SSeries p r`. -/
noncomputable def zetaElem (p r : ℕ) [Fact p.Prime] : SSeries p r :=
  varXi1 p r + varXi2 p r + varXi1 p r * varXi2 p r

theorem zetaElem_def (p r : ℕ) [Fact p.Prime] :
    zetaElem p r = varXi1 p r + varXi2 p r + varXi1 p r * varXi2 p r := rfl

@[simp]
theorem gammaAlgEquiv_varXi1 {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) :
    gammaAlgEquiv σH (varXi1 p r) = varXi2 p r := by
  rw [gammaAlgEquiv, renameEquiv_apply_eq, varXi1, MvPowerSeries.rename_X, gammaSwap_idxX1, varXi2]

@[simp]
theorem gammaAlgEquiv_varXi2 {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) :
    gammaAlgEquiv σH (varXi2 p r) = varXi1 p r := by
  rw [gammaAlgEquiv, renameEquiv_apply_eq, varXi2, MvPowerSeries.rename_X, gammaSwap_idxX2, varXi1]

/-- `zetaElem p r` is fixed by `gammaAlgEquiv σH` for every `σH`. -/
@[simp]
theorem gammaAlgEquiv_zetaElem {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) :
    gammaAlgEquiv σH (zetaElem p r) = zetaElem p r := by
  simp only [zetaElem, map_add, map_mul, gammaAlgEquiv_varXi1, gammaAlgEquiv_varXi2]; ring

/-! ### 2. Change-of-Variables Automorphism, Projections, and Section $\Psi$ -/

/-- Inverse of `1 + X i` in `MvPowerSeries σ A`. -/
noncomputable def invOneAddVar {A : Type*} [CommRing A] {σ : Type*} (i : σ) :
    MvPowerSeries σ A :=
  ↑(IsUnit.unit (MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp : IsUnit (MvPowerSeries.constantCoeff
      (1 + MvPowerSeries.X i : MvPowerSeries σ A)))))⁻¹

/-- `(1 + X i) * invOneAddVar i = 1` in `MvPowerSeries`. -/
theorem one_add_X_mul_invOneAddVar {A : Type*} [CommRing A] {σ : Type*} (i : σ) :
    (1 + MvPowerSeries.X i : MvPowerSeries σ A) * invOneAddVar i = 1 :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp : IsUnit (MvPowerSeries.constantCoeff (1 + MvPowerSeries.X i : MvPowerSeries σ A))))
    |>.mul_val_inv

/-- `invOneAddVar i * (1 + X i) = 1` in `MvPowerSeries`. -/
theorem invOneAddVar_mul_one_add_X {A : Type*} [CommRing A] {σ : Type*} (i : σ) :
    invOneAddVar i * (1 + MvPowerSeries.X i : MvPowerSeries σ A) = 1 := by
  rw [mul_comm, one_add_X_mul_invOneAddVar]

/-- Any algebra endomorphism fixing `X i` also fixes `invOneAddVar i`. -/
theorem invOneAddVar_fixed_of_map_X {R : Type*} [CommRing R] {σ : Type*}
    (φ : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) {i : σ}
    (hi : φ (MvPowerSeries.X i) = MvPowerSeries.X i) : φ (invOneAddVar i) = invOneAddVar i := by
  have h1 := congrArg φ (one_add_X_mul_invOneAddVar (A := R) i)
  rw [map_mul, map_add, map_one, hi] at h1
  calc φ (invOneAddVar i)
      = (invOneAddVar i * ((1 : MvPowerSeries σ R) + MvPowerSeries.X i)) *
          φ (invOneAddVar i) := by rw [invOneAddVar_mul_one_add_X, one_mul]
    _ = invOneAddVar i * (((1 : MvPowerSeries σ R) + MvPowerSeries.X i) *
          φ (invOneAddVar i)) := by rw [mul_assoc]
    _ = invOneAddVar i := by rw [h1, mul_one]

/-- `R`-algebra automorphism of `MvPowerSeries σ R` sending `X i₂ ↦ X i₁ + X i₂ + X i₁ * X i₂`
and fixing `X j` for all `j ≠ i₂` (when `i₁ ≠ i₂` and `σ` is finite). -/
noncomputable def coordChangeEquiv {R : Type*} [CommRing R] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) :
    MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R :=
  let fwd : σ → MvPowerSeries σ R := fun j ↦
    if j = i₂ then MvPowerSeries.X i₁ + MvPowerSeries.X i₂ + MvPowerSeries.X i₁ * MvPowerSeries.X i₂
    else MvPowerSeries.X j
  let inv : σ → MvPowerSeries σ R := fun j ↦
    if j = i₂ then (MvPowerSeries.X i₂ - MvPowerSeries.X i₁) * invOneAddVar i₁
    else MvPowerSeries.X j
  have hfwd : MvPowerSeries.HasSubst fwd := MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
    dsimp only [fwd]; split_ifs <;> simp [map_add, map_mul, MvPowerSeries.constantCoeff_X]
  have hinv : MvPowerSeries.HasSubst inv := MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
    dsimp only [inv]; split_ifs <;> simp [map_mul, map_sub, MvPowerSeries.constantCoeff_X]
  AlgEquiv.ofAlgHom (MvPowerSeries.substAlgHom hfwd) (MvPowerSeries.substAlgHom hinv)
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.substAlgHom_apply,
        AlgHom.id_apply, MvPowerSeries.subst_comp_subst_apply hinv hfwd]
      have hfam : (fun s ↦ MvPowerSeries.subst fwd (inv s)) = MvPowerSeries.X := by
        funext s; dsimp only [inv]; split_ifs with hs
        · rw [hs, MvPowerSeries.subst_mul hfwd, MvPowerSeries.subst_sub hfwd,
            MvPowerSeries.subst_X hfwd, MvPowerSeries.subst_X hfwd]
          simp only [fwd, ↓reduceIte, hne]
          have hu : ((1 : MvPowerSeries σ R) + MvPowerSeries.X i₁) *
              MvPowerSeries.subst fwd (invOneAddVar (A := R) i₁) = 1 := by
            have h1 := congrArg (MvPowerSeries.substAlgHom hfwd)
              (one_add_X_mul_invOneAddVar (A := R) i₁)
            simp only [map_mul, map_add, map_one, MvPowerSeries.substAlgHom_apply,
              MvPowerSeries.subst_X hfwd, fwd, ite_eq_right hne] at h1
            exact h1
          have hsub : (MvPowerSeries.X i₁ : MvPowerSeries σ R) + MvPowerSeries.X i₂ +
              MvPowerSeries.X i₁ * MvPowerSeries.X i₂ - MvPowerSeries.X i₁ =
              ((1 : MvPowerSeries σ R) + MvPowerSeries.X i₁) * MvPowerSeries.X i₂ := by ring
          rw [hsub, mul_right_comm ((1 : MvPowerSeries σ R) + MvPowerSeries.X i₁), hu, one_mul]
        · rw [MvPowerSeries.subst_X hfwd]; simp [fwd, hs]
      rw [hfam, MvPowerSeries.subst_self, id_eq])
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.substAlgHom_apply,
        AlgHom.id_apply, MvPowerSeries.subst_comp_subst_apply hfwd hinv]
      have hfam : (fun s ↦ MvPowerSeries.subst inv (fwd s)) = MvPowerSeries.X := by
        funext s; dsimp only [fwd]; split_ifs with hs
        · rw [hs, MvPowerSeries.subst_add hinv, MvPowerSeries.subst_add hinv,
            MvPowerSeries.subst_mul hinv, MvPowerSeries.subst_X hinv, MvPowerSeries.subst_X hinv]
          simp only [inv, ↓reduceIte, hne]
          have hfact : (MvPowerSeries.X i₁ : MvPowerSeries σ R) +
              (MvPowerSeries.X i₂ - MvPowerSeries.X i₁) * invOneAddVar i₁ +
              MvPowerSeries.X i₁ * ((MvPowerSeries.X i₂ - MvPowerSeries.X i₁) * invOneAddVar i₁) =
              MvPowerSeries.X i₁ + (((1 : MvPowerSeries σ R) + MvPowerSeries.X i₁) *
                invOneAddVar i₁) * (MvPowerSeries.X i₂ - MvPowerSeries.X i₁) := by ring
          rw [hfact, one_add_X_mul_invOneAddVar]; ring
        · rw [MvPowerSeries.subst_X hinv]; simp [inv, hs]
      rw [hfam, MvPowerSeries.subst_self, id_eq])

theorem coordChangeEquiv_def {R : Type*} [CommRing R] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) (f : MvPowerSeries σ R) :
    coordChangeEquiv (R := R) i₁ i₂ hne f =
      MvPowerSeries.subst
        (fun j ↦ if j = i₂ then MvPowerSeries.X i₁ + MvPowerSeries.X i₂ +
          MvPowerSeries.X i₁ * MvPowerSeries.X i₂ else MvPowerSeries.X j) f := by
  dsimp only [coordChangeEquiv]
  rw [AlgEquiv.ofAlgHom_apply, MvPowerSeries.substAlgHom_apply]

@[simp]
theorem coordChangeEquiv_X_self {R : Type*} [CommRing R] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) :
    coordChangeEquiv (R := R) i₁ i₂ hne (MvPowerSeries.X i₂) =
      MvPowerSeries.X i₁ + MvPowerSeries.X i₂ + MvPowerSeries.X i₁ * MvPowerSeries.X i₂ := by
  dsimp only [coordChangeEquiv]
  rw [AlgEquiv.ofAlgHom_apply, MvPowerSeries.substAlgHom_X]
  simp

@[simp]
theorem coordChangeEquiv_X_of_ne {R : Type*} [CommRing R] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) {j : σ} (hj : j ≠ i₂) :
    coordChangeEquiv (R := R) i₁ i₂ hne (MvPowerSeries.X j) = MvPowerSeries.X j := by
  dsimp only [coordChangeEquiv]
  rw [AlgEquiv.ofAlgHom_apply, MvPowerSeries.substAlgHom_X]
  simp [hj]

@[simp]
theorem coordChangeEquiv_symm_X_of_ne {R : Type*} [CommRing R] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) {j : σ} (hj : j ≠ i₂) :
    (coordChangeEquiv (R := R) i₁ i₂ hne).symm (MvPowerSeries.X j) = MvPowerSeries.X j :=
  (coordChangeEquiv i₁ i₂ hne).symm_apply_eq.mpr (coordChangeEquiv_X_of_ne i₁ i₂ hne hj).symm

theorem coordChangeEquiv_symm_zeta {R : Type*} [CommRing R] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) :
    (coordChangeEquiv (R := R) i₁ i₂ hne).symm
      (MvPowerSeries.X i₁ + MvPowerSeries.X i₂ + MvPowerSeries.X i₁ * MvPowerSeries.X i₂) =
      MvPowerSeries.X i₂ :=
  (coordChangeEquiv i₁ i₂ hne).symm_apply_eq.mpr (coordChangeEquiv_X_self i₁ i₂ hne).symm

/-- `coordChangeEquiv` is continuous in the product topology on `MvPowerSeries σ ℤ_[p]`. -/
theorem continuous_coordChangeEquiv {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) :
    Continuous ⇑(coordChangeEquiv (R := ℤ_[p]) i₁ i₂ hne) := by
  let fwd : σ → MvPowerSeries σ ℤ_[p] := fun j ↦
    if j = i₂ then MvPowerSeries.X i₁ + MvPowerSeries.X i₂ + MvPowerSeries.X i₁ * MvPowerSeries.X i₂
    else MvPowerSeries.X j
  have hc : ∀ j : σ, MvPowerSeries.constantCoeff (fwd j) = 0 := fun j ↦ by
    dsimp only [fwd]; split_ifs <;> simp [map_add, map_mul, MvPowerSeries.constantCoeff_X]
  have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have hev : MvPowerSeries.HasEval fwd :=
    ⟨fun s ↦ MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hc s),
      by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot⟩
  have heq : (⇑(coordChangeEquiv (R := ℤ_[p]) i₁ i₂ hne) :
      MvPowerSeries σ ℤ_[p] → MvPowerSeries σ ℤ_[p]) = MvPowerSeries.aeval hev :=
    funext fun f ↦ by
      dsimp only [coordChangeEquiv]
      simpa using MvPowerSeries.aeval_subst (ε := AlgHom.id ℤ_[p] _) ha continuous_id hev f
  rw [heq]; exact MvPowerSeries.continuous_aeval hev

/-- The inverse of `coordChangeEquiv` is continuous in the product topology. -/
theorem continuous_coordChangeEquiv_symm {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ]
    [DecidableEq σ] (i₁ i₂ : σ) (hne : i₁ ≠ i₂) :
    Continuous ⇑(coordChangeEquiv (R := ℤ_[p]) i₁ i₂ hne).symm := by
  let inv : σ → MvPowerSeries σ ℤ_[p] := fun j ↦
    if j = i₂ then (MvPowerSeries.X i₂ - MvPowerSeries.X i₁) * invOneAddVar i₁
    else MvPowerSeries.X j
  have hc : ∀ j : σ, MvPowerSeries.constantCoeff (inv j) = 0 := fun j ↦ by
    dsimp only [inv]; split_ifs <;> simp [map_mul, map_sub, MvPowerSeries.constantCoeff_X]
  have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have hev : MvPowerSeries.HasEval inv :=
    ⟨fun s ↦ MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hc s),
      by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot⟩
  have heq : (⇑(coordChangeEquiv (R := ℤ_[p]) i₁ i₂ hne).symm :
      MvPowerSeries σ ℤ_[p] → MvPowerSeries σ ℤ_[p]) = MvPowerSeries.aeval hev :=
    funext fun f ↦ by
      dsimp only [coordChangeEquiv]
      simpa using MvPowerSeries.aeval_subst (ε := AlgHom.id ℤ_[p] _) ha continuous_id hev f
  rw [heq]; exact MvPowerSeries.continuous_aeval hev

/-- Algebra endomorphism of `MvPowerSeries σ R` setting `X k ↦ 0` and fixing `X j` for `j ≠ k`. -/
noncomputable def zeroVarHom {R : Type*} [CommRing R] {σ : Type*} [Finite σ] [DecidableEq σ]
    (k : σ) : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R :=
  MvPowerSeries.substAlgHom
    (a := fun j : σ ↦ if j = k then (0 : MvPowerSeries σ R) else MvPowerSeries.X j)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      split_ifs <;> simp [MvPowerSeries.constantCoeff_X])

@[simp]
theorem zeroVarHom_X_self {R : Type*} [CommRing R] {σ : Type*} [Finite σ] [DecidableEq σ]
    (k : σ) : zeroVarHom (R := R) k (MvPowerSeries.X k) = 0 := by
  have ha : MvPowerSeries.HasSubst
      (fun j : σ ↦ if j = k then (0 : MvPowerSeries σ R) else MvPowerSeries.X j) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      split_ifs <;> simp [MvPowerSeries.constantCoeff_X]
  simp [zeroVarHom, MvPowerSeries.subst_X ha]

@[simp]
theorem zeroVarHom_X_of_ne {R : Type*} [CommRing R] {σ : Type*} [Finite σ] [DecidableEq σ]
    {j k : σ} (hjk : j ≠ k) : zeroVarHom (R := R) k (MvPowerSeries.X j) = MvPowerSeries.X j := by
  have ha : MvPowerSeries.HasSubst
      (fun j : σ ↦ if j = k then (0 : MvPowerSeries σ R) else MvPowerSeries.X j) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      split_ifs <;> simp [MvPowerSeries.constantCoeff_X]
  simp [zeroVarHom, MvPowerSeries.subst_X ha, hjk]

/-- `R`-linear left inverse to multiplication by `X k` on `MvPowerSeries σ R`. -/
noncomputable def divVar {R : Type*} [CommRing R] {σ : Type*} (k : σ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f := fun m ↦ MvPowerSeries.coeff (m + Finsupp.single k 1) f
  map_add' f g := by ext m; exact map_add (MvPowerSeries.coeff (m + Finsupp.single k 1)) f g
  map_smul' r f := by ext m; exact map_smul (MvPowerSeries.coeff (m + Finsupp.single k 1)) r f

@[simp]
theorem divVar_mul_X {R : Type*} [CommRing R] {σ : Type*} (k : σ) (g : MvPowerSeries σ R) :
    divVar k (g * MvPowerSeries.X k) = g := by
  ext d; change MvPowerSeries.coeff (d + Finsupp.single k 1) (g * MvPowerSeries.X k) = _
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_add_mul_monomial, mul_one]

/-- Coefficient formula for `zeroVarHom k`. -/
theorem coeff_zeroVarHom {R : Type*} [CommRing R] {σ : Type*} [Finite σ] [DecidableEq σ]
    (k : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (zeroVarHom k f) = if d k = 0 then MvPowerSeries.coeff d f else 0 := by
  have ha : MvPowerSeries.HasSubst
      (fun j : σ ↦ if j = k then (0 : MvPowerSeries σ R) else MvPowerSeries.X j) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      split_ifs <;> simp [MvPowerSeries.constantCoeff_X]
  have hterm : ∀ e : σ →₀ ℕ,
      (e.prod fun s n ↦ (if s = k then (0 : MvPowerSeries σ R) else MvPowerSeries.X s) ^ n) =
        if e k = 0 then MvPowerSeries.monomial e 1 else 0 := fun e ↦ by
    by_cases hek : e k = 0
    · simp only [hek, ↓reduceIte, Finsupp.prod]
      have h1 : ∀ s ∈ e.support,
          (if s = k then (0 : MvPowerSeries σ R) else MvPowerSeries.X s) ^ e s =
            MvPowerSeries.X s ^ e s := fun s hs ↦ by
        rw [ite_eq_right (fun h ↦ by subst h; simp [hek] at hs)]
      rw [Finset.prod_congr rfl h1, ← Finsupp.prod, MvPowerSeries.monomial_one_eq]
    · simp only [hek, ↓reduceIte, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hek) (by simp [zero_pow hek])
  rw [zeroVarHom, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst ha]
  by_cases hdk : d k = 0
  · simp only [hdk, ↓reduceIte]; rw [finsum_eq_single _ d]
    · rw [hterm d, ite_eq_left hdk, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro e hed; rw [hterm e]
      split_ifs with hek
      · rw [MvPowerSeries.coeff_monomial_ne hed.symm, smul_zero]
      · simp
  · simp only [hdk, ↓reduceIte]; refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_; rw [hterm e]
    split_ifs with hek
    · rw [MvPowerSeries.coeff_monomial_ne (fun h : d = e ↦ hdk (h ▸ hek)), smul_zero]
    · simp

theorem divVar_mul_X_add_zeroVarHom {R : Type*} [CommRing R] {σ : Type*} [Finite σ] [DecidableEq σ]
    (k : σ) (f : MvPowerSeries σ R) :
    divVar k f * MvPowerSeries.X k + zeroVarHom k f = f := by
  ext d; rw [map_add, MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one,
    coeff_zeroVarHom]
  by_cases hdk : d k = 0
  · have hle : ¬ (Finsupp.single k 1 ≤ d) := fun h ↦ by have := h k; simp [hdk] at this
    simp [hle, hdk]
  · have hle : Finsupp.single k 1 ≤ d := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp only [Finsupp.single_eq_same]; omega
      · simp [hjk]
    simp only [hle, ↓reduceIte, hdk, add_zero]
    change MvPowerSeries.coeff (d - Finsupp.single k 1 + Finsupp.single k 1) f = _
    rw [tsub_add_cancel_of_le hle]

/-- Projection `π₁ : SSeries p r →ₐ[ℤ_[p]] SSeries p r` setting `ζ ↦ 0` and fixing `S(1)`. -/
noncomputable def pi1 (p r : ℕ) [Fact p.Prime] : SSeries p r →ₐ[ℤ_[p]] SSeries p r :=
  (coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)).toAlgHom.comp
    ((zeroVarHom (idxX2 r)).comp
      (coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)).symm.toAlgHom)

/-- Projection `π₂ : SSeries p r →ₐ[ℤ_[p]] SSeries p r` setting `ζ ↦ 0` and fixing `S(2)`. -/
noncomputable def pi2 (p r : ℕ) [Fact p.Prime] : SSeries p r →ₐ[ℤ_[p]] SSeries p r :=
  (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)).toAlgHom.comp
    ((pi1 p r).comp (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)).toAlgHom)

private lemma renameEquiv_swapLastPerm_zetaElem (p r : ℕ) [Fact p.Prime] :
    MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r) (zetaElem p r) = zetaElem p r := by
  dsimp only [zetaElem, varXi1, varXi2]
  rw [map_add, map_add, map_mul, renameEquiv_apply_eq, renameEquiv_apply_eq,
    MvPowerSeries.rename_X, MvPowerSeries.rename_X, swapLastPerm_idxX1, swapLastPerm_idxX2]; ring

/-- Swapping `ξ₁` and `ξ₂` twice on `SSeries p r` is the identity. -/
theorem renameEquiv_swapLastPerm_involutive (p r : ℕ) [Fact p.Prime] (x : SSeries p r) :
    MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)
      (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r) x) = x :=
  rename_involutive_apply (swapLastPerm_involutive r) x

@[simp]
theorem pi1_zetaElem (p r : ℕ) [Fact p.Prime] : pi1 p r (zetaElem p r) = 0 := by
  simp only [pi1, zetaElem, varXi1, varXi2, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    Function.comp_apply, coordChangeEquiv_symm_zeta, zeroVarHom_X_self, map_zero]

@[simp]
theorem pi2_zetaElem (p r : ℕ) [Fact p.Prime] : pi2 p r (zetaElem p r) = 0 := by
  simp only [pi2, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    renameEquiv_swapLastPerm_zetaElem, pi1_zetaElem, map_zero]

/-- `ℤ_p`-linear left inverse to multiplication by `zetaElem p r` on `SSeries p r`. -/
noncomputable def divZeta (p r : ℕ) [Fact p.Prime] : SSeries p r →ₗ[ℤ_[p]] SSeries p r :=
  (coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r)
    (idxX1_ne_idxX2 r)).toLinearEquiv.toLinearMap.comp
    ((divVar (idxX2 r)).comp
      (coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r)
        (idxX1_ne_idxX2 r)).symm.toLinearEquiv.toLinearMap)

@[simp]
theorem divZeta_mul_zetaElem (p r : ℕ) [Fact p.Prime] (b : SSeries p r) :
    divZeta p r (b * zetaElem p r) = b := by
  simp only [divZeta, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AlgEquiv.toLinearEquiv_apply, map_mul, zetaElem, varXi1, varXi2,
    coordChangeEquiv_symm_zeta, divVar_mul_X, AlgEquiv.apply_symm_apply]

theorem divZeta_mul_zetaElem_add_pi1 (p r : ℕ) [Fact p.Prime] (a : SSeries p r) :
    divZeta p r a * zetaElem p r + pi1 p r a = a := by
  have h := congrArg (coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r))
    (divVar_mul_X_add_zeroVarHom (idxX2 r)
      ((coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)).symm a))
  simp only [map_add, map_mul, coordChangeEquiv_X_self, AlgEquiv.apply_symm_apply] at h; exact h

/-- First `ℤ_p`-linear section `Ψ₁(a) = ζ⁻¹(a - π₁(a))` of multiplication by `ζ`. -/
noncomputable def psi1 (p r : ℕ) [Fact p.Prime] : SSeries p r →ₗ[ℤ_[p]] SSeries p r :=
  (divZeta p r).comp (LinearMap.id - (pi1 p r).toLinearMap)

/-- Second `ℤ_p`-linear section `Ψ₂(a) = ζ⁻¹(a - π₂(a))` of multiplication by `ζ`. -/
noncomputable def psi2 (p r : ℕ) [Fact p.Prime] : SSeries p r →ₗ[ℤ_[p]] SSeries p r :=
  (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)).toLinearEquiv.toLinearMap.comp
    ((psi1 p r).comp
      (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)).toLinearEquiv.toLinearMap)

theorem psi2_def (p r : ℕ) [Fact p.Prime] :
    psi2 p r = (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)).toLinearEquiv.toLinearMap.comp
      ((psi1 p r).comp
        (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm r)).toLinearEquiv.toLinearMap) := rfl

@[simp]
theorem psi1_mul_zetaElem (p r : ℕ) [Fact p.Prime] (b : SSeries p r) :
    psi1 p r (b * zetaElem p r) = b := by simp [psi1, map_mul]

@[simp]
theorem psi2_mul_zetaElem (p r : ℕ) [Fact p.Prime] (b : SSeries p r) :
    psi2 p r (b * zetaElem p r) = b := by
  simp only [psi2, LinearMap.coe_comp, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
    Function.comp_apply, map_mul, renameEquiv_swapLastPerm_zetaElem, psi1_mul_zetaElem,
    renameEquiv_swapLastPerm_involutive]

private lemma hasEval_of_constantCoeff_zero {p : ℕ} [Fact p.Prime] {σ τ : Type*} [Finite σ]
    {a : σ → MvPowerSeries τ ℤ_[p]} (hc : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) :
    MvPowerSeries.HasEval a where
  hpow s := MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hc s)
  tendsto_zero := by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot

private lemma continuous_subst_of_constantCoeff_zero {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    [Finite σ] {a : σ → MvPowerSeries τ ℤ_[p]}
    (hc : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) :
    Continuous (MvPowerSeries.subst (R := ℤ_[p]) (S := ℤ_[p]) a) := by
  have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have hb := hasEval_of_constantCoeff_zero hc
  have heq : MvPowerSeries.subst (R := ℤ_[p]) (S := ℤ_[p]) a = MvPowerSeries.aeval hb :=
    funext fun f ↦ by
      simpa using MvPowerSeries.aeval_subst (ε := AlgHom.id ℤ_[p] _) ha continuous_id hb f
  rw [heq]; exact MvPowerSeries.continuous_aeval hb

/-- `MvPowerSeries.substAlgHom` is continuous when every substituted series has zero constant
term. -/
theorem continuous_substAlgHom_of_constantCoeff_zero {p : ℕ} [Fact p.Prime]
    {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ ℤ_[p]}
    (ha : MvPowerSeries.HasSubst a) (hc : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) :
    Continuous ⇑(MvPowerSeries.substAlgHom (R := ℤ_[p]) (S := ℤ_[p]) ha) := by
  have h : (⇑(MvPowerSeries.substAlgHom (R := ℤ_[p]) (S := ℤ_[p]) ha) :
      MvPowerSeries σ ℤ_[p] → MvPowerSeries τ ℤ_[p]) = MvPowerSeries.subst a :=
    funext (MvPowerSeries.substAlgHom_apply ha)
  rw [h]; exact continuous_subst_of_constantCoeff_zero hc

/-- Continuous `ℤ_p`-algebra homomorphisms from `MvPowerSeries` are determined on `X i`. -/
theorem algHom_ext_of_continuous_X {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {g₁ g₂ : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries τ ℤ_[p]}
    (hg₁ : Continuous ⇑g₁) (hg₂ : Continuous ⇑g₂)
    (hX : ∀ i : σ, g₁ (MvPowerSeries.X i) = g₂ (MvPowerSeries.X i)) :
    g₁ = g₂ := by
  have hev₁ : MvPowerSeries.HasEval (fun i : σ ↦ g₁ (MvPowerSeries.X i)) :=
    (MvPowerSeries.HasEval.X (R := ℤ_[p]) (σ := σ)).map hg₁
  have hev₂ : MvPowerSeries.HasEval (fun i : σ ↦ g₂ (MvPowerSeries.X i)) :=
    (MvPowerSeries.HasEval.X (R := ℤ_[p]) (σ := σ)).map hg₂
  have mid : MvPowerSeries.aeval (R := ℤ_[p]) hev₁ = MvPowerSeries.aeval (R := ℤ_[p]) hev₂ := by
    apply DFunLike.ext'
    rw [MvPowerSeries.coe_aeval, MvPowerSeries.coe_aeval]
    simp only [hX]
  exact (MvPowerSeries.aeval_unique (R := ℤ_[p]) hg₁).symm.trans
    (mid.trans (MvPowerSeries.aeval_unique (R := ℤ_[p]) hg₂))

/-- Any continuous `ℤ_p`-algebra endomorphism of `SSeries p r` fixing `X (idxX1 r)`, `X (idxX2 r)`,
and commuting with `coordChangeEquiv` and `zeroVarHom` on the remaining variables commutes with
`psi1 p r`. -/
theorem endom_comm_psi1_of_fix {p r : ℕ} [Fact p.Prime]
    (τ : SSeries p r →ₐ[ℤ_[p]] SSeries p r) (hcont : Continuous ⇑τ)
    (hX1 : τ (MvPowerSeries.X (idxX1 r)) = MvPowerSeries.X (idxX1 r))
    (hX2 : τ (MvPowerSeries.X (idxX2 r)) = MvPowerSeries.X (idxX2 r))
    (h_other : ∀ i : Fin (r + 2), i ≠ idxX2 r →
      coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)
        (τ (MvPowerSeries.X i)) = τ (MvPowerSeries.X i) ∧
      (coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)).symm
        (τ (MvPowerSeries.X i)) = τ (MvPowerSeries.X i) ∧
      zeroVarHom (R := ℤ_[p]) (idxX2 r) (τ (MvPowerSeries.X i)) = τ (MvPowerSeries.X i))
    (f : SSeries p r) : τ (psi1 p r f) = psi1 p r (τ f) := by
  let φ := coordChangeEquiv (R := ℤ_[p]) (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)
  have hcfwd : ∀ j : Fin (r + 2), MvPowerSeries.constantCoeff
      (if j = idxX2 r then MvPowerSeries.X (idxX1 r) + MvPowerSeries.X (idxX2 r) +
        MvPowerSeries.X (idxX1 r) * MvPowerSeries.X (idxX2 r)
      else (MvPowerSeries.X j : SSeries p r)) = 0 := fun j ↦ by
    split_ifs <;> simp [map_add, map_mul, MvPowerSeries.constantCoeff_X]
  have hcinv : ∀ j : Fin (r + 2), MvPowerSeries.constantCoeff
      (if j = idxX2 r then
        (MvPowerSeries.X (idxX2 r) - MvPowerSeries.X (idxX1 r)) * invOneAddVar (idxX1 r)
      else (MvPowerSeries.X j : SSeries p r)) = 0 := fun j ↦ by
    split_ifs <;> simp [map_mul, map_sub, MvPowerSeries.constantCoeff_X]
  have hcz : ∀ j : Fin (r + 2), MvPowerSeries.constantCoeff
      (if j = idxX2 r then (0 : SSeries p r) else MvPowerSeries.X j) = 0 := fun j ↦ by
    split_ifs <;> simp [MvPowerSeries.constantCoeff_X]
  have hphi : ∀ g : SSeries p r, τ (φ g) = φ (τ g) := by
    have hcφ : Continuous ⇑φ.toAlgHom :=
      continuous_coordChangeEquiv (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)
    refine DFunLike.congr_fun (algHom_ext_of_continuous_X
      (g₁ := τ.comp φ.toAlgHom) (g₂ := φ.toAlgHom.comp τ)
      (hcont.comp hcφ) (hcφ.comp hcont) fun i ↦ ?_)
    by_cases hi : i = idxX2 r
    · subst hi; simp [φ, coordChangeEquiv_X_self, hX1, hX2]
    · simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        φ, coordChangeEquiv_X_of_ne _ _ _ hi, (h_other i hi).1]
  have hphi_symm : ∀ g : SSeries p r, τ (φ.symm g) = φ.symm (τ g) := by
    have hcφs : Continuous ⇑φ.symm.toAlgHom :=
      continuous_coordChangeEquiv_symm (idxX1 r) (idxX2 r) (idxX1_ne_idxX2 r)
    refine DFunLike.congr_fun (algHom_ext_of_continuous_X
      (g₁ := τ.comp φ.symm.toAlgHom) (g₂ := φ.symm.toAlgHom.comp τ)
      (hcont.comp hcφs) (hcφs.comp hcont) fun i ↦ ?_)
    by_cases hi : i = idxX2 r
    · subst hi
      have hsymm : φ.symm (MvPowerSeries.X (idxX2 r)) =
          (MvPowerSeries.X (idxX2 r) - MvPowerSeries.X (idxX1 r)) * invOneAddVar (idxX1 r) := by
        apply φ.injective
        have hφ_inv : φ (invOneAddVar (idxX1 r)) = invOneAddVar (idxX1 r) :=
          invOneAddVar_fixed_of_map_X φ.toAlgHom
            (coordChangeEquiv_X_of_ne _ _ _ (idxX1_ne_idxX2 r))
        simp only [φ, AlgEquiv.apply_symm_apply, map_mul, map_sub, coordChangeEquiv_X_self,
          coordChangeEquiv_X_of_ne _ _ _ (idxX1_ne_idxX2 r), hφ_inv]
        have hfact : (MvPowerSeries.X (idxX1 r) + MvPowerSeries.X (idxX2 r) +
            MvPowerSeries.X (idxX1 r) * MvPowerSeries.X (idxX2 r) - MvPowerSeries.X (idxX1 r)) *
            invOneAddVar (idxX1 r) =
            MvPowerSeries.X (idxX2 r) * (((1 : SSeries p r) + MvPowerSeries.X (idxX1 r)) *
              invOneAddVar (idxX1 r)) := by ring
        rw [hfact, one_add_X_mul_invOneAddVar, mul_one]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        hsymm, map_mul, map_sub, hX1, hX2, invOneAddVar_fixed_of_map_X τ hX1]
    · simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        φ, coordChangeEquiv_symm_X_of_ne _ _ _ hi, (h_other i hi).2.1]
  have hzero : ∀ g : SSeries p r, τ (zeroVarHom (idxX2 r) g) = zeroVarHom (idxX2 r) (τ g) := by
    have hcz0 : Continuous ⇑(zeroVarHom (R := ℤ_[p]) (idxX2 r)) :=
      continuous_substAlgHom_of_constantCoeff_zero _ hcz
    refine DFunLike.congr_fun (algHom_ext_of_continuous_X
      (g₁ := τ.comp (zeroVarHom (R := ℤ_[p]) (idxX2 r)))
      (g₂ := (zeroVarHom (R := ℤ_[p]) (idxX2 r)).comp τ)
      (hcont.comp hcz0) (hcz0.comp hcont) fun i ↦ ?_)
    by_cases hi : i = idxX2 r
    · subst hi; simp [hX2]
    · simp [hi, (h_other i hi).2.2]
  have hdiv : ∀ g : SSeries p r, τ (divVar (idxX2 r) g) = divVar (idxX2 r) (τ g) := fun g ↦ by
    have h1 := congrArg τ (divVar_mul_X_add_zeroVarHom (idxX2 r) g)
    rw [map_add, map_mul, hX2, hzero] at h1
    have h2 := divVar_mul_X_add_zeroVarHom (idxX2 r) (τ g)
    have hdiv0 := congrArg (divVar (idxX2 r))
      (show (τ (divVar (idxX2 r) g) - divVar (idxX2 r) (τ g)) *
        MvPowerSeries.X (idxX2 r) = 0 by linear_combination h1 - h2)
    rw [divVar_mul_X, map_zero] at hdiv0; exact sub_eq_zero.mp hdiv0
  simp only [psi1, pi1, divZeta, LinearMap.coe_comp, LinearMap.sub_apply, LinearMap.id_coe,
    id_eq, AlgHom.toLinearMap_apply, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply, Function.comp_apply]
  change τ (φ (divVar (idxX2 r) (φ.symm (f - φ (zeroVarHom (idxX2 r) (φ.symm f)))))) =
    φ (divVar (idxX2 r) (φ.symm (τ f - φ (zeroVarHom (idxX2 r) (φ.symm (τ f))))))
  rw [hphi, hdiv, hphi_symm, map_sub, hphi, hzero, hphi_symm]

private lemma tauPerm_eq_idxX2_iff {r : ℕ} (σH : Equiv.Perm (Fin r)) (i : Fin (r + 2)) :
    tauPerm σH i = idxX2 r ↔ i = idxX2 r := by
  constructor
  · intro h
    have hsymm : (tauPerm σH).symm (idxX2 r) = idxX2 r :=
      (tauPerm σH).symm_apply_eq.mpr (tauPerm_idxX2 σH).symm
    simpa [hsymm] using congrArg (tauPerm σH).symm h
  · rintro rfl; exact tauPerm_idxX2 σH

private lemma continuous_rename_fin {p : ℕ} [Fact p.Prime] {m k : ℕ} (e : Fin m → Fin k) :
    Continuous ⇑(MvPowerSeries.rename (R := ℤ_[p]) e) := by
  have h : (⇑(MvPowerSeries.rename (R := ℤ_[p]) e) :
      MvPowerSeries (Fin m) ℤ_[p] → MvPowerSeries (Fin k) ℤ_[p]) =
      MvPowerSeries.subst ((MvPowerSeries.X (R := ℤ_[p]) : Fin k → _) ∘ e) :=
    funext (MvPowerSeries.rename_eq_subst _)
  rw [h]; exact continuous_subst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _

/-- `MvPowerSeries.renameEquiv` on finite variable types is continuous. -/
theorem continuous_renameEquiv_fin {p : ℕ} [Fact p.Prime] {m k : ℕ} (e : Fin m ≃ Fin k) :
    Continuous ⇑(MvPowerSeries.renameEquiv ℤ_[p] e) := continuous_rename_fin e

private lemma rename_tauPerm_comm_psi1 {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r))
    (f : SSeries p r) :
    MvPowerSeries.rename (tauPerm σH) (psi1 p r f) =
      psi1 p r (MvPowerSeries.rename (tauPerm σH) f) := by
  refine endom_comm_psi1_of_fix _ (continuous_rename_fin _) (by simp) (by simp) (fun i hi ↦ ?_) f
  have hi' : tauPerm σH i ≠ idxX2 r := fun h ↦ hi ((tauPerm_eq_idxX2_iff σH i).mp h)
  rw [MvPowerSeries.rename_X]
  exact ⟨coordChangeEquiv_X_of_ne _ _ _ hi',
    coordChangeEquiv_symm_X_of_ne _ _ _ hi', zeroVarHom_X_of_ne hi'⟩

/-- `gammaAlgEquiv σH` intertwines `psi1` with `psi2`. -/
theorem gammaAlgEquiv_psi1 {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) (a : SSeries p r) :
    gammaAlgEquiv σH (psi1 p r a) = psi2 p r (gammaAlgEquiv σH a) := by
  have hg1 : ∀ x : SSeries p r, gammaAlgEquiv σH x =
      MvPowerSeries.rename (swapLastPerm r) (MvPowerSeries.rename (tauPerm σH) x) := fun x ↦ by
    rw [gammaAlgEquiv, renameEquiv_apply_eq]
    exact (MvPowerSeries.rename_rename (tauPerm σH) (swapLastPerm r) x).symm
  have hg2 : ∀ x : SSeries p r, MvPowerSeries.rename (swapLastPerm r) (gammaAlgEquiv σH x) =
      MvPowerSeries.rename (tauPerm σH) x := fun x ↦ by
    rw [hg1 x, rename_involutive_apply (swapLastPerm_involutive r)]
  simp only [psi2, LinearMap.coe_comp, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
    Function.comp_apply, renameEquiv_apply_eq, hg1 (psi1 p r a),
    rename_tauPerm_comm_psi1 σH a, hg2 a]

/-- When `σH` is an involution on `Fin r`, `gammaAlgEquiv σH` intertwines `psi2` with `psi1`. -/
theorem gammaAlgEquiv_psi2 {p r : ℕ} [Fact p.Prime] {σH : Equiv.Perm (Fin r)}
    (hσ : ∀ j, σH (σH j) = j) (a : SSeries p r) :
    gammaAlgEquiv σH (psi2 p r a) = psi1 p r (gammaAlgEquiv σH a) := by
  have h1 := congrArg (gammaAlgEquiv σH) (gammaAlgEquiv_psi1 σH (gammaAlgEquiv σH a))
  rw [gammaAlgEquiv_involutive hσ, gammaAlgEquiv_involutive hσ] at h1; exact h1.symm

/-- The `Sym₂`-equivariant `ℤ_p`-linear section
`Ψ = ½ (Ψ₁ + Ψ₂) : SSeries p r →ₗ[ℤ_[p]] QSeries p r` of multiplication by `ζ`. -/
noncomputable def psi (p r : ℕ) [Fact p.Prime] : SSeries p r →ₗ[ℤ_[p]] QSeries p r where
  toFun a := (2 : ℚ_[p])⁻¹ • (toQSeries p r (psi1 p r a) + toQSeries p r (psi2 p r a))
  map_add' a b := by simp only [map_add, smul_add]; abel
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply, toQSeries_smul, ← smul_add]
    exact smul_comm (2 : ℚ_[p])⁻¹ (algebraMap ℤ_[p] ℚ_[p] c) _

/-- `Ψ(b * ζ) = b` for every `b : SSeries p r` (embedded in `QSeries p r`). -/
theorem psi_mul_zeta (p r : ℕ) [Fact p.Prime] (b : SSeries p r) :
    psi p r (b * zetaElem p r) = toQSeries p r b := by
  change (2 : ℚ_[p])⁻¹ • (toQSeries p r (psi1 p r (b * zetaElem p r)) +
    toQSeries p r (psi2 p r (b * zetaElem p r))) = toQSeries p r b
  rw [psi1_mul_zetaElem, psi2_mul_zetaElem, ← two_smul ℚ_[p], smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℚ_[p]) ≠ 0), one_smul]

/-- `Ψ` is `Sym₂`-equivariant: `Ψ(a^γ) = Ψ(a)^γ` for every involution `σH`. -/
theorem psi_gamma {p r : ℕ} [Fact p.Prime] {σH : Equiv.Perm (Fin r)}
    (hσ : ∀ j, σH (σH j) = j) (a : SSeries p r) :
    psi p r (gammaAlgEquiv σH a) = gammaQAlgEquiv σH (psi p r a) := by
  change (2 : ℚ_[p])⁻¹ • (toQSeries p r (psi1 p r (gammaAlgEquiv σH a)) +
    toQSeries p r (psi2 p r (gammaAlgEquiv σH a))) =
    gammaQAlgEquiv σH ((2 : ℚ_[p])⁻¹ • (toQSeries p r (psi1 p r a) + toQSeries p r (psi2 p r a)))
  simp only [map_smul, map_add, ← toQSeries_gammaAlgEquiv,
    gammaAlgEquiv_psi1 σH, gammaAlgEquiv_psi2 hσ, add_comm]

/-! ### 3. Intersection $S(1 - \gamma) \cap S\zeta = S(1 - \gamma)\zeta$ -/

/-- Skew-symmetrization operator `s ↦ s - s^γ` (`s · (1 - γ)`) on `SSeries p r`. -/
noncomputable def skew {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r))
    (s : SSeries p r) : SSeries p r := s - gammaAlgEquiv σH s

theorem skew_def {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) (s : SSeries p r) :
    skew σH s = s - gammaAlgEquiv σH s := rfl

theorem skew_mul_zetaElem {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) (c : SSeries p r) :
    skew σH c * zetaElem p r = skew σH (c * zetaElem p r) := by
  simp only [skew, sub_mul, map_mul, gammaAlgEquiv_zetaElem]

/-- On `SSeries p r`, any element negated by the involution `gammaAlgEquiv σH` lies in the
image of `skew σH` (valid for all primes `p`, including `p = 2`). -/
theorem exists_skew_eq_of_gammaAlgEquiv_eq_neg {p r : ℕ} [Fact p.Prime]
    {σH : Equiv.Perm (Fin r)} (hσ : ∀ j, σH (σH j) = j) {b : SSeries p r}
    (hb : gammaAlgEquiv σH b = -b) : ∃ c : SSeries p r, b = skew σH c := by
  classical
  let ι : (Fin (r + 2) →₀ ℕ) ≃ (Fin (r + 2) →₀ ℕ) :=
    (Finsupp.domCongr (gammaSwap σH)).toEquiv
  have hι_apply : ∀ (d : Fin (r + 2) →₀ ℕ) (i : Fin (r + 2)), ι d i = d (gammaSwap σH i) := by
    intro d i
    have hsymm : (gammaSwap σH).symm i = gammaSwap σH i :=
      (gammaSwap σH).symm_apply_eq.mpr (gammaSwap_involutive hσ i).symm
    change d ((gammaSwap σH).symm i) = d (gammaSwap σH i); rw [hsymm]
  have hι_inv : ∀ d, ι (ι d) = d := fun d ↦ by
    ext i; rw [hι_apply, hι_apply, gammaSwap_involutive hσ]
  have hcoeff_gamma : ∀ (f : SSeries p r) (d : Fin (r + 2) →₀ ℕ),
      MvPowerSeries.coeff d (gammaAlgEquiv σH f) = MvPowerSeries.coeff (ι d) f := by
    intro f d
    have hemb : Finsupp.embDomain (gammaSwap σH).toEmbedding (ι d) = d := by
      ext i
      have h1 := Finsupp.embDomain_apply_self (gammaSwap σH).toEmbedding (ι d) (gammaSwap σH i)
      have h2 : (gammaSwap σH).toEmbedding (gammaSwap σH i) = i := gammaSwap_involutive hσ i
      rw [h2] at h1; rw [h1, hι_apply, gammaSwap_involutive hσ]
    have h1 := MvPowerSeries.coeff_embDomain_rename (gammaSwap σH).toEmbedding f (ι d)
    simpa [gammaAlgEquiv, renameEquiv_apply_eq, hemb] using h1
  have hcoeff_b : ∀ d, MvPowerSeries.coeff (ι d) b = -MvPowerSeries.coeff d b := fun d ↦ by
    rw [← hcoeff_gamma b d, hb, map_neg]
  let lo : LinearOrder (Fin (r + 2) →₀ ℕ) := WellOrderingRel.isWellOrder.linearOrder
  let c : SSeries p r := fun d ↦ if lo.lt d (ι d) then MvPowerSeries.coeff d b else 0
  refine ⟨c, MvPowerSeries.ext fun d ↦ ?_⟩
  rw [skew, map_sub, hcoeff_gamma c d]; change MvPowerSeries.coeff d b = c d - c (ι d)
  rcases @lt_trichotomy _ lo d (ι d) with hlt | heq | hgt
  · have hnot : ¬ lo.lt (ι d) (ι (ι d)) := by rw [hι_inv]; exact @lt_asymm _ lo.toPreorder _ _ hlt
    dsimp only [c]; rw [ite_eq_left hlt, ite_eq_right hnot, sub_zero]
  · have hnot : ¬ lo.lt d (ι d) := by rw [← heq]; exact @lt_irrefl _ lo.toPreorder d
    have hb0 : MvPowerSeries.coeff d b = 0 := by
      have h2 := hcoeff_b d; rw [← heq] at h2
      have hmul : (2 : ℤ_[p]) * MvPowerSeries.coeff d b = 0 := by
        rw [two_mul]; nth_rw 2 [h2]; exact add_neg_cancel _
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    dsimp only [c]; rw [ite_eq_right hnot, ← heq, ite_eq_right hnot, sub_self, hb0]
  · have hnot : ¬ lo.lt d (ι d) := @lt_asymm _ lo.toPreorder _ _ hgt
    have hgt' : lo.lt (ι d) (ι (ι d)) := by rwa [hι_inv]
    dsimp only [c]; rw [ite_eq_right hnot, ite_eq_left hgt', zero_sub, hcoeff_b d, neg_neg]

/-- If `a(1 - γ) = bζ` in `SSeries p r`, then `b = c(1 - γ)` for some `c : SSeries p r`. -/
theorem skewSym_inter_zeta {p r : ℕ} [Fact p.Prime] {σH : Equiv.Perm (Fin r)}
    (hσ : ∀ j, σH (σH j) = j) {a b : SSeries p r}
    (h : skew σH a = b * zetaElem p r) : ∃ c : SSeries p r, b = skew σH c := by
  have hpsi := congrArg (psi p r) h
  rw [skew, map_sub, psi_gamma hσ, psi_mul_zeta] at hpsi
  have hq : gammaQAlgEquiv σH (toQSeries p r b) = -toQSeries p r b := by
    rw [← hpsi, map_sub, gammaQAlgEquiv_involutive hσ, neg_sub]
  rw [← toQSeries_gammaAlgEquiv, ← map_neg] at hq
  exact exists_skew_eq_of_gammaAlgEquiv_eq_neg hσ (toQSeries_injective p r hq)

/-- Set-theoretic characterization `S(1 - γ) ∩ Sζ = S(1 - γ)ζ = (Sζ)(1 - γ)`. -/
theorem mem_skewSym_inter_zeta_iff {p r : ℕ} [Fact p.Prime] {σH : Equiv.Perm (Fin r)}
    (hσ : ∀ j, σH (σH j) = j) (x : SSeries p r) :
    ((∃ a, x = skew σH a) ∧ (∃ b, x = b * zetaElem p r)) ↔
      ∃ c, x = skew σH c * zetaElem p r := by
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩; obtain ⟨c, rfl⟩ := skewSym_inter_zeta hσ hb; exact ⟨c, hb⟩
  · rintro ⟨c, rfl⟩; exact ⟨⟨c * zetaElem p r, skew_mul_zetaElem σH c⟩, ⟨skew σH c, rfl⟩⟩


end Papers.arxiv_2505_04816
