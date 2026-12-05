module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Antoine Tonnoir,
   Pierre-Henri Tournier, "Modal analysis of a domain decomposition method for Maxwell's
   equations in a waveguide", arXiv:2502.15548 (v3), https://arxiv.org/abs/2502.15548v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2502_15548.WaveguideModes

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Subdomain Decomposition, Schwarz Problem, and Impedance / PML Transmission Operators

Subdomain overlap geometry, continuous parallel Schwarz iteration problem `\eqref{pb:Schwarz-ite}`,
impedance transmission operator (`\eqref{def:op-T-ik}`), and finite/infinite PML transmission
operators (`\eqref{eq:lambdaPML-compact}`) (`arXiv:2502.15548v3`, Sections 3 and 3.1).

## Main declarations

- **Subdomain decomposition and Schwarz PDE**: `SubdomainDecomp.rightEnd_sub_leftEnd`,
  `SubdomainDecomp.leftEnd_succ_sub_leftEnd`, `SubdomainDecomp.rightEnd_succ_sub_rightEnd`,
  `SubdomainDecomp.prev_rightEnd_sub_leftEnd`, `SubdomainDecomp.leftEnd_succ_lt_rightEnd`,
  `SubdomainDecomp.overlap_eq`, `SubdomainDecomp.mem_globalDomain_iff_exists_subdomain`,
  `SubdomainDecomp.leftInterface`, `SubdomainDecomp.rightInterface`, `IsSchwarzIterate`.
- **Impedance transmission operator**: `impedanceTransOp_add`, `impedanceTransOp_smul`,
  `impedanceTransOp_diag`.
- **PML coordinate stretching, finite-PML fields, and infinite-PML limits**:
  `pmlStretchedCoord_leftEnd`, `pmlStretchedCoord_rightEnd`, `continuous_pmlStretchedCoord`,
  `hasDerivAt_pmlStretchedCoord_right`, `hasDerivAt_pmlStretchedCoord_left`,
  `pmlRightModeField`, `pmlStretchedCurl`, `pmlRightModeField_end_pec`,
  `pmlRightModeField_interface_trace`, `pmlStretchedCurl_pmlRightModeField_te`,
  `pmlStretchedCurl_pmlRightModeField_tem`, `pmlStretchedCurl_pmlRightModeField_tm`,
  `tendsto_pmlModalFactor_atTop`, `tendsto_pmlModalSymbolTE_atTop`,
  `tendsto_pmlModalSymbolTM_atTop`, `tendsto_pmlModalSymbolTEM_atTop`,
  `re_I_mul_mul_one_add_I_mul_neg`, `tendsto_pmlModalSymbolTE_atTop_of_physical`,
  `tendsto_pmlModalSymbolTM_atTop_of_physical`, `tendsto_pmlModalSymbolTEM_atTop_of_physical`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 3 (`\label{sec:DD}`, `\eqref{eq:IC}`, `\eqref{pb:Schwarz-ite}`,
Figure `\ref{fig1:schemaDD}`), and Subsection 3.1 (`\label{subsec:TC}`, `\eqref{eq:op-T-diag}`,
`\eqref{def:op-T-ik}`, `\eqref{eq:lambdaPML-compact}`, Remark `paper_SciComp.tex:721-731`).

## Statement notes

None for the subdomain overlap geometry, finite-PML reflection identities, and infinite-PML limit
$\lambda_i^{\rm T} \to -\mu_i^{\rm T,+}$ formalized here: `arXiv:2502.15548v3` updated the
infinite-PML limit remark (`paper_SciComp.tex:721-731`) to $\lambda_i^{\rm T} = -\mu_i^{\rm T,+}$.
See `Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`) for downstream
$\ell = +\infty$ notes on Proposition `\ref{prop:nilpotent}`.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

/-! ### 1. Subdomain Overlap Geometry and Continuous Schwarz Problem -/

section SubdomainGeometry

/-- Axial length $b_l - a_l = L + 2\delta$ of each subdomain $\Omega_l = [a_l, b_l] \times S$. -/
theorem SubdomainDecomp.rightEnd_sub_leftEnd (D : SubdomainDecomp) (l : ℕ) :
    D.rightEnd l - D.leftEnd l = D.L + 2 * D.δ := by
  simp only [SubdomainDecomp.rightEnd_apply]; ring

/-- Step between consecutive left endpoints $a_{l+1} - a_l = L + \delta$. -/
theorem SubdomainDecomp.leftEnd_succ_sub_leftEnd (D : SubdomainDecomp) (l : ℕ) :
    D.leftEnd (l + 1) - D.leftEnd l = D.L + D.δ := by
  simp only [SubdomainDecomp.leftEnd_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Step between consecutive right endpoints $b_{l+1} - b_l = L + \delta$. -/
theorem SubdomainDecomp.rightEnd_succ_sub_rightEnd (D : SubdomainDecomp) (l : ℕ) :
    D.rightEnd (l + 1) - D.rightEnd l = D.L + D.δ := by
  simp only [SubdomainDecomp.rightEnd_apply, SubdomainDecomp.leftEnd_apply, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Overlap width $b_l - a_{l+1} = \delta$ between consecutive subdomains $\Omega_l$ and
$\Omega_{l+1}$. -/
theorem SubdomainDecomp.prev_rightEnd_sub_leftEnd (D : SubdomainDecomp) (l : ℕ) :
    D.rightEnd l - D.leftEnd (l + 1) = D.δ := by
  simp only [SubdomainDecomp.rightEnd_apply, SubdomainDecomp.leftEnd_apply, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Strict overlap inequality $a_{l+1} < b_l$ for consecutive subdomains. -/
theorem SubdomainDecomp.leftEnd_succ_lt_rightEnd (D : SubdomainDecomp) (l : ℕ) :
    D.leftEnd (l + 1) < D.rightEnd l := by
  linarith [D.prev_rightEnd_sub_leftEnd l, D.hδ]

/-- Characterization of the intersection $\Omega_l \cap \Omega_{l+1} = [a_{l+1}, b_l] \times S$
of two consecutive subdomains. -/
theorem SubdomainDecomp.overlap_eq (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) :
    D.subdomain S l ∩ D.subdomain S (l + 1) =
      {x : Vec3R | D.leftEnd (l + 1) ≤ x 0 ∧ x 0 ≤ D.rightEnd l ∧ (x 1, x 2) ∈ S} := by
  ext x
  simp only [Set.mem_inter_iff, SubdomainDecomp.mem_subdomain_iff, Set.mem_ofPred_eq]
  have ha : D.leftEnd l ≤ D.leftEnd (l + 1) := by
    linarith [D.leftEnd_succ_sub_leftEnd l, D.hL, D.hδ]
  have hb : D.rightEnd l ≤ D.rightEnd (l + 1) := by
    linarith [D.rightEnd_succ_sub_rightEnd l, D.hL, D.hδ]
  exact ⟨fun ⟨⟨_, hxb, hxS⟩, ⟨hxa, _, _⟩⟩ ↦ ⟨hxa, hxb, hxS⟩,
    fun ⟨hxa, hxb, hxS⟩ ↦ ⟨⟨ha.trans hxa, hxb, hxS⟩, ⟨hxa, hxb.trans hb, hxS⟩⟩⟩

/-- Global waveguide covering $\widetilde{\Omega} = \bigcup_{l=0}^{N-1} \Omega_l$. -/
theorem SubdomainDecomp.mem_globalDomain_iff_exists_subdomain (D : SubdomainDecomp)
    (S : Set (ℝ × ℝ)) (x : Vec3R) :
    x ∈ D.globalDomain S ↔ ∃ l : Fin D.N, x ∈ D.subdomain S l := by
  classical
  have hstep : 0 ≤ D.L + D.δ := by linarith [D.hL, D.hδ]
  have hleft_mono : ∀ l : ℕ, D.leftEnd 0 ≤ D.leftEnd l := fun l ↦ by
    simp only [SubdomainDecomp.leftEnd_apply, Nat.cast_zero, zero_mul, add_zero,
      le_add_iff_nonneg_right]
    exact mul_nonneg (Nat.cast_nonneg l) hstep
  have hright_mono : ∀ {l m : ℕ}, l ≤ m → D.rightEnd l ≤ D.rightEnd m := fun {l m} hlm ↦ by
    simp only [SubdomainDecomp.rightEnd_apply, SubdomainDecomp.leftEnd_apply]
    have hcast : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlm
    nlinarith
  constructor
  · intro hx
    rw [SubdomainDecomp.mem_globalDomain_iff] at hx
    rcases hx with ⟨hx0, hxN, hxS⟩
    let s : Finset (Fin D.N) := Finset.univ.filter fun l : Fin D.N ↦ D.leftEnd l ≤ x 0
    have h0_mem : (⟨0, D.hN⟩ : Fin D.N) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
    have hs_ne : s.Nonempty := ⟨⟨0, D.hN⟩, h0_mem⟩
    let l₀ : Fin D.N := s.max' hs_ne
    have hl₀_mem := s.max'_mem hs_ne
    have hl₀_le : D.leftEnd l₀ ≤ x 0 := (Finset.mem_filter.mp hl₀_mem).2
    refine ⟨l₀, ?_⟩
    rw [SubdomainDecomp.mem_subdomain_iff]
    refine ⟨hl₀_le, ?_, hxS⟩
    by_cases hlast : (l₀ : ℕ) = D.N - 1
    · rwa [hlast]
    · have hlt : (l₀ : ℕ) + 1 < D.N := by omega
      let l₁ : Fin D.N := ⟨(l₀ : ℕ) + 1, hlt⟩
      have hl₁_not : l₁ ∉ s := fun hmem ↦ by
        have hle : (l₁ : ℕ) ≤ (l₀ : ℕ) := Finset.le_max' s l₁ hmem
        simp only [l₁] at hle
        omega
      have hx_lt : x 0 < D.leftEnd l₁ := by
        by_contra hge
        exact hl₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
      exact hx_lt.le.trans (D.leftEnd_succ_lt_rightEnd l₀).le
  · rintro ⟨l, hl⟩
    rw [SubdomainDecomp.mem_subdomain_iff] at hl
    rcases hl with ⟨hla, hlb, hxS⟩
    rw [SubdomainDecomp.mem_globalDomain_iff]
    exact ⟨(hleft_mono l).trans hla, hlb.trans (hright_mono (by omega)), hxS⟩

/-- Left axial interface $\Gamma_{l,l-1} = \{a_l\} \times S$ of subdomain $\Omega_l$. -/
def SubdomainDecomp.leftInterface (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) : Set Vec3R :=
  {x : Vec3R | x 0 = D.leftEnd l ∧ (x 1, x 2) ∈ S}

/-- Definitional unfolding of `SubdomainDecomp.leftInterface`. -/
theorem SubdomainDecomp.leftInterface_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) :
    D.leftInterface S l = {x : Vec3R | x 0 = D.leftEnd l ∧ (x 1, x 2) ∈ S} := by rfl

/-- Membership characterization for `SubdomainDecomp.leftInterface`. -/
@[simp, grind =]
theorem SubdomainDecomp.mem_leftInterface_iff {D : SubdomainDecomp} {S : Set (ℝ × ℝ)} {l : ℕ}
    {x : Vec3R} :
    x ∈ D.leftInterface S l ↔ x 0 = D.leftEnd l ∧ (x 1, x 2) ∈ S := by exact Iff.rfl

/-- Right axial interface $\Gamma_{l,l+1} = \{b_l\} \times S$ of subdomain $\Omega_l$. -/
def SubdomainDecomp.rightInterface (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) : Set Vec3R :=
  {x : Vec3R | x 0 = D.rightEnd l ∧ (x 1, x 2) ∈ S}

/-- Definitional unfolding of `SubdomainDecomp.rightInterface`. -/
theorem SubdomainDecomp.rightInterface_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) :
    D.rightInterface S l = {x : Vec3R | x 0 = D.rightEnd l ∧ (x 1, x 2) ∈ S} := by rfl

/-- Membership characterization for `SubdomainDecomp.rightInterface`. -/
@[simp, grind =]
theorem SubdomainDecomp.mem_rightInterface_iff {D : SubdomainDecomp} {S : Set (ℝ × ℝ)} {l : ℕ}
    {x : Vec3R} :
    x ∈ D.rightInterface S l ↔ x 0 = D.rightEnd l ∧ (x 1, x 2) ∈ S := by exact Iff.rfl

/-- Continuous parallel Schwarz algorithm `\eqref{pb:Schwarz-ite}` on an overlapping waveguide
decomposition `D`: at every iteration $n$, $\mathbf{E}^{n+1,l}$ solves $\mathcal{L}(\mathbf{E})
= \mathbf{f}_l$ on $\Omega_l$, matches $\mathcal{B}(\mathbf{E}^{n, l\pm 1})$ on interior axial
interfaces $\Gamma_{l, l\pm 1}$ (and boundary data $\mathbf{g}_{\rm L}, \mathbf{g}_{\rm R}$ on
the exterior ends), and satisfies lateral PEC conditions on $[a_l, b_l] \times \partial S$. -/
def IsSchwarzIterate (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (ν : (ℝ × ℝ) → ℝ × ℝ) (k : ℂ)
    (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (f : Fin D.N → Vec3R → Vec3C)
    (gLeft gRight : Vec3R → Vec3C) (E : ℕ → Fin D.N → Vec3R → Vec3C) : Prop :=
  ∀ (n : ℕ) (l : Fin D.N),
    (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k (E (n + 1) l) x = f l x) ∧
    (∀ x ∈ D.leftInterface S l,
      if hl : 0 < (l : ℕ) then
        schwarzBoundaryOp negEXNormal T (E (n + 1) l) x =
          schwarzBoundaryOp negEXNormal T (E n ⟨(l : ℕ) - 1, by omega⟩) x
      else schwarzBoundaryOp negEXNormal T (E (n + 1) l) x = gLeft x) ∧
    (∀ x ∈ D.rightInterface S l,
      if hr : (l : ℕ) + 1 < D.N then
        schwarzBoundaryOp eXNormal T (E (n + 1) l) x =
          schwarzBoundaryOp eXNormal T (E n ⟨(l : ℕ) + 1, hr⟩) x
      else schwarzBoundaryOp eXNormal T (E (n + 1) l) x = gRight x) ∧
    (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
      E (n + 1) l x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)

/-- Definitional unfolding of `IsSchwarzIterate`. -/
theorem isSchwarzIterate_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (ν : (ℝ × ℝ) → ℝ × ℝ)
    (k : ℂ) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (f : Fin D.N → Vec3R → Vec3C)
    (gLeft gRight : Vec3R → Vec3C) (E : ℕ → Fin D.N → Vec3R → Vec3C) :
    IsSchwarzIterate D S ν k T f gLeft gRight E ↔
      ∀ (n : ℕ) (l : Fin D.N),
        (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k (E (n + 1) l) x = f l x) ∧
        (∀ x ∈ D.leftInterface S l,
          if hl : 0 < (l : ℕ) then
            schwarzBoundaryOp negEXNormal T (E (n + 1) l) x =
              schwarzBoundaryOp negEXNormal T (E n ⟨(l : ℕ) - 1, by omega⟩) x
          else schwarzBoundaryOp negEXNormal T (E (n + 1) l) x = gLeft x) ∧
        (∀ x ∈ D.rightInterface S l,
          if hr : (l : ℕ) + 1 < D.N then
            schwarzBoundaryOp eXNormal T (E (n + 1) l) x =
              schwarzBoundaryOp eXNormal T (E n ⟨(l : ℕ) + 1, hr⟩) x
          else schwarzBoundaryOp eXNormal T (E (n + 1) l) x = gRight x) ∧
        (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
          E (n + 1) l x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) := by
  exact Iff.rfl

/-- Characterization of `IsSchwarzIterate`. -/
theorem isSchwarzIterate_iff (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (ν : (ℝ × ℝ) → ℝ × ℝ)
    (k : ℂ) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (f : Fin D.N → Vec3R → Vec3C)
    (gLeft gRight : Vec3R → Vec3C) (E : ℕ → Fin D.N → Vec3R → Vec3C) :
    IsSchwarzIterate D S ν k T f gLeft gRight E ↔
      ∀ (n : ℕ) (l : Fin D.N),
        (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k (E (n + 1) l) x = f l x) ∧
        (∀ x ∈ D.leftInterface S l,
          if hl : 0 < (l : ℕ) then
            schwarzBoundaryOp negEXNormal T (E (n + 1) l) x =
              schwarzBoundaryOp negEXNormal T (E n ⟨(l : ℕ) - 1, by omega⟩) x
          else schwarzBoundaryOp negEXNormal T (E (n + 1) l) x = gLeft x) ∧
        (∀ x ∈ D.rightInterface S l,
          if hr : (l : ℕ) + 1 < D.N then
            schwarzBoundaryOp eXNormal T (E (n + 1) l) x =
              schwarzBoundaryOp eXNormal T (E n ⟨(l : ℕ) + 1, hr⟩) x
          else schwarzBoundaryOp eXNormal T (E (n + 1) l) x = gRight x) ∧
        (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
          E (n + 1) l x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) := by
  exact Iff.rfl

end SubdomainGeometry

/-! ### 2. Impedance and PML Transmission Operators -/

section TransmissionOperators

/-- Additivity of the impedance transmission operator `impedanceTransOp k`. -/
theorem impedanceTransOp_add (k : ℂ) (u v : Vec3R → Vec3C) (x : Vec3R) :
    impedanceTransOp k (fun y ↦ u y + v y) x =
      impedanceTransOp k u x + impedanceTransOp k v x := by
  simp [impedanceTransOp_apply, smul_add]

/-- Complex scalar homogeneity of the impedance transmission operator `impedanceTransOp k`. -/
theorem impedanceTransOp_smul (k c : ℂ) (u : Vec3R → Vec3C) (x : Vec3R) :
    impedanceTransOp k (fun y ↦ c • u y) x = c • impedanceTransOp k u x := by
  rw [impedanceTransOp_apply, impedanceTransOp_apply, smul_comm]

/-- Diagonalization of `impedanceTransOp k` (`\eqref{def:op-T-ik}`) with symbol $-i k$ on every
tangential trace field. -/
theorem impedanceTransOp_diag (k : ℂ) (v : Vec3R → Vec3C) (n : Vec3R) (x : Vec3R) :
    impedanceTransOp k (fun y ↦ v y ⨯₃ realToComplexVec n) x =
      (-Complex.I * k) • (v x ⨯₃ realToComplexVec n) :=
  impedanceTransOp_apply k (fun y ↦ v y ⨯₃ realToComplexVec n) x

/-- Left interface continuity `pmlStretchedCoord a b σ a = a` when $a \le b$. -/
theorem pmlStretchedCoord_leftEnd {a b σ : ℝ} (hab : a ≤ b) :
    pmlStretchedCoord a b σ a = (a : ℂ) :=
  pmlStretchedCoord_of_mem_Icc le_rfl hab

/-- Right interface continuity `pmlStretchedCoord a b σ b = b` when $a \le b$. -/
theorem pmlStretchedCoord_rightEnd {a b σ : ℝ} (hab : a ≤ b) :
    pmlStretchedCoord a b σ b = (b : ℂ) :=
  pmlStretchedCoord_of_mem_Icc hab le_rfl

/-- Global continuity of the piecewise complex PML stretched coordinate $\widetilde{x}$ on
$\mathbb{R}$ when $a \le b$. -/
theorem continuous_pmlStretchedCoord {a b σ : ℝ} (hab : a ≤ b) :
    Continuous (pmlStretchedCoord a b σ) := by
  let rightExpr : ℝ → ℂ := fun x ↦ (x : ℂ) + Complex.I * (σ : ℂ) * ((x - b : ℝ) : ℂ)
  let leftExpr : ℝ → ℂ := fun x ↦ (x : ℂ) - Complex.I * (σ : ℂ) * ((x - a : ℝ) : ℂ)
  have hRightC : Continuous rightExpr :=
    Complex.continuous_ofReal.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hLeftC : Continuous leftExpr :=
    Complex.continuous_ofReal.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hMidLeft : Continuous fun x : ℝ ↦ if a ≤ x then (x : ℂ) else leftExpr x :=
    Continuous.if_le Complex.continuous_ofReal hLeftC continuous_const continuous_id
      fun x hx ↦ by simp [leftExpr, ← hx]
  have heq : pmlStretchedCoord a b σ =
      fun x : ℝ ↦ if x ≤ b then (if a ≤ x then (x : ℂ) else leftExpr x) else rightExpr x := by
    ext x
    rw [pmlStretchedCoord_def]
    by_cases hb : b < x
    · simp [hb, not_le.mpr hb, rightExpr]
    · have hxb : x ≤ b := not_lt.mp hb
      by_cases ha : x < a
      · simp [hb, ha, hxb, not_le.mpr ha, leftExpr]
      · simp [hb, ha, hxb, not_lt.mp ha]
  rw [heq]
  refine Continuous.if_le hMidLeft hRightC continuous_id continuous_const fun x hx ↦ ?_
  subst hx
  simp [rightExpr, hab]

/-- Derivative $\frac{d}{dx}\widetilde{x}(x) = 1 + i\sigma$ in the right PML region $x > b$. -/
theorem hasDerivAt_pmlStretchedCoord_right {a b σ x : ℝ} (hx : b < x) :
    HasDerivAt (pmlStretchedCoord a b σ) (1 + Complex.I * (σ : ℂ)) x := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (σ : ℂ) * ((t - b : ℝ) : ℂ)
  have hf : HasDerivAt f (1 + Complex.I * (σ : ℂ)) x := by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (x - b) := Complex.ofRealCLM.hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ ((t - b : ℝ) : ℂ)) 1 x := by
      simpa only [Function.comp_def, one_smul] using hof.scomp x ((hasDerivAt_id' x).sub_const b)
    simpa [f] using hid.fun_add (hsub.const_mul (Complex.I * (σ : ℂ)))
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact pmlStretchedCoord_of_gt ht

/-- Derivative $\frac{d}{dx}\widetilde{x}(x) = 1 - i\sigma$ in the left PML region $x < a$. -/
theorem hasDerivAt_pmlStretchedCoord_left {a b σ x : ℝ} (hab : a ≤ b) (hx : x < a) :
    HasDerivAt (pmlStretchedCoord a b σ) (1 - Complex.I * (σ : ℂ)) x := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) - Complex.I * (σ : ℂ) * ((t - a : ℝ) : ℂ)
  have hf : HasDerivAt f (1 - Complex.I * (σ : ℂ)) x := by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (x - a) := Complex.ofRealCLM.hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ)) 1 x := by
      simpa only [Function.comp_def, one_smul] using hof.scomp x ((hasDerivAt_id' x).sub_const a)
    simpa [f] using hid.fun_sub (hsub.const_mul (Complex.I * (σ : ℂ)))
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hx] with t ht
  exact pmlStretchedCoord_of_lt hab ht

/-- Finite right-PML modal electric field (`paper_SciComp.tex:651-662`) on $x \ge b$ truncated by
homogeneous PEC at $x = b + \ell$:
$e^{i\beta(1+i\sigma)(x-b)} \widehat{U}^+ - e^{2i\beta(1+i\sigma)\ell}
e^{-i\beta(1+i\sigma)(x-b)} \widehat{U}^-$. -/
noncomputable def pmlRightModeField (β σ : ℂ) (ℓ b : ℝ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    (x : Vec3R) : Vec3C :=
  Complex.exp (Complex.I * β * (1 + Complex.I * σ) * ((x 0 - b : ℝ) : ℂ)) • Uplus (x 1, x 2) -
    (Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) *
      Complex.exp (-Complex.I * β * (1 + Complex.I * σ) * ((x 0 - b : ℝ) : ℂ))) •
      Uminus (x 1, x 2)

/-- Definitional unfolding of `pmlRightModeField`. -/
theorem pmlRightModeField_def (β σ : ℂ) (ℓ b : ℝ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    (x : Vec3R) :
    pmlRightModeField β σ ℓ b Uplus Uminus x =
      Complex.exp (Complex.I * β * (1 + Complex.I * σ) * ((x 0 - b : ℝ) : ℂ)) •
          Uplus (x 1, x 2) -
        (Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) *
          Complex.exp (-Complex.I * β * (1 + Complex.I * σ) * ((x 0 - b : ℝ) : ℂ))) •
          Uminus (x 1, x 2) := by rfl

/-- Complex-stretched curl operator $\nabla_{\widetilde{x}} \times u$ in a PML with stretch factor
$s = 1 + i\sigma$, scaling $\partial_x$ by $s^{-1}$. -/
noncomputable def pmlStretchedCurl (s : ℂ) (u : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
    partialDerivC 2 (fun y ↦ u y 0) x - s⁻¹ * partialDerivC 0 (fun y ↦ u y 2) x,
    s⁻¹ * partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x]

/-- Definitional unfolding of `pmlStretchedCurl`. -/
theorem pmlStretchedCurl_def (s : ℂ) (u : Vec3R → Vec3C) (x : Vec3R) :
    pmlStretchedCurl s u x =
      ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
        partialDerivC 2 (fun y ↦ u y 0) x - s⁻¹ * partialDerivC 0 (fun y ↦ u y 2) x,
        s⁻¹ * partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x] := by
  rfl

/-- Outer PML boundary vanishing at $x = b + \ell$: `pmlRightModeField` has zero tangential trace
when $\widehat{U}^+ \times \mathbf{e}_x = \widehat{U}^- \times \mathbf{e}_x$. -/
theorem pmlRightModeField_end_pec (β σ : ℂ) (ℓ b : ℝ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    {x : Vec3R} (hx : x 0 = b + ℓ)
    (htr : Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal =
      Uminus (x 1, x 2) ⨯₃ realToComplexVec eXNormal) :
    pmlRightModeField β σ ℓ b Uplus Uminus x ⨯₃ realToComplexVec eXNormal = 0 := by
  rw [pmlRightModeField_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, ← htr, ← sub_smul]
  have hx0 : ((x 0 - b : ℝ) : ℂ) = (ℓ : ℂ) := by rw [hx]; push_cast; ring
  have hexp : Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) *
      Complex.exp (-Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) =
      Complex.exp (Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hx0, hexp, sub_self, zero_smul]

/-- Tangential trace of `pmlRightModeField` at the PML interface $x = b$:
$(E^{\rm PML} \times \mathbf{e}_x)|_{x=b} = (1 - r)(\widehat{U}^+ \times \mathbf{e}_x)$
with $r = e^{2i\beta(1+i\sigma)\ell}$. -/
theorem pmlRightModeField_interface_trace (β σ : ℂ) (ℓ b : ℝ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    {x : Vec3R} (hx : x 0 = b)
    (htr : Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal =
      Uminus (x 1, x 2) ⨯₃ realToComplexVec eXNormal) :
    pmlRightModeField β σ ℓ b Uplus Uminus x ⨯₃ realToComplexVec eXNormal =
      (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ))) •
        (Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal) := by
  rw [pmlRightModeField_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, ← htr, ← sub_smul, hx]
  simp

private lemma partialDerivC_stretched_mode (c₀ s β : ℂ) {U : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ U (x 1, x 2)) (i j : Fin 3) :
    partialDerivC i
        (fun y ↦ c₀ * Complex.exp (Complex.I * β * s * (y 0 : ℂ)) * U (y 1, y 2) j) x =
      c₀ * match i with
      | 0 => Complex.I * (s * β) * (Complex.exp (Complex.I * (s * β) * (x 0 : ℂ)) *
          U (x 1, x 2) j)
      | 1 => Complex.exp (Complex.I * (s * β) * (x 0 : ℂ)) *
          partialY (fun p ↦ U p j) (x 1, x 2)
      | 2 => Complex.exp (Complex.I * (s * β) * (x 0 : ℂ)) *
          partialZ (fun p ↦ U p j) (x 1, x 2) := by
  have hfn :
      (fun y : Vec3R ↦ c₀ * Complex.exp (Complex.I * β * s * (y 0 : ℂ)) * U (y 1, y 2) j) =
        fun y ↦ c₀ • waveguideModeField (s * β) U y j := by
    ext y
    rw [waveguideModeField_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
      show Complex.I * β * s * (y 0 : ℂ) = Complex.I * (s * β) * (y 0 : ℂ) by ring]
  have hdiff : DifferentiableAt ℝ (fun y ↦ waveguideModeField (s * β) U y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x
      (differentiableAt_waveguideModeField (s * β) hU)
  rw [hfn, partialDerivC_smul_complex c₀ hdiff, smul_eq_mul]
  match i with
  | 0 => rw [partialDerivC_waveguideModeField_zero (s * β) hU j, waveguideModeField_apply,
      Pi.smul_apply, smul_eq_mul]
  | 1 => rw [partialDerivC_waveguideModeField_one (s * β) hU j]
  | 2 => rw [partialDerivC_waveguideModeField_two (s * β) hU j]

private lemma pmlStretchedCurl_waveguide (c₀ s β : ℂ) (hs : s ≠ 0) {U : (ℝ × ℝ) → Vec3C}
    {x : Vec3R} (hU : DifferentiableAt ℝ U (x 1, x 2)) :
    pmlStretchedCurl s
      (fun y ↦ (c₀ * Complex.exp (Complex.I * β * s * (y 0 : ℂ))) • U (y 1, y 2)) x =
      (c₀ * Complex.exp (Complex.I * β * s * (x 0 : ℂ) - Complex.I * β * (x 0 : ℂ))) •
        curl3DC (waveguideModeField β U) x := by
  have hexp :
      Complex.exp (Complex.I * β * s * (x 0 : ℂ) - Complex.I * β * (x 0 : ℂ)) *
          Complex.exp (Complex.I * β * (x 0 : ℂ)) =
        Complex.exp (Complex.I * (s * β) * (x 0 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [pmlStretchedCurl_def, curl3DC_waveguideModeField β hU]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hd0 := partialDerivC_stretched_mode c₀ s β hU 0
  have hd1 := partialDerivC_stretched_mode c₀ s β hU 1
  have hd2 := partialDerivC_stretched_mode c₀ s β hU 2
  have hex : Complex.exp (Complex.I * (s * β) * (x 0 : ℂ)) =
      Complex.exp (Complex.I * β * s * (x 0 : ℂ) - Complex.I * β * (x 0 : ℂ)) *
        Complex.exp (Complex.I * β * (x 0 : ℂ)) := hexp.symm
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hd1 2, hd2 1, hex]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hd2 0, hd0 2,
      hex]
    field_simp
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hd0 1, hd1 0, hex]
    field_simp

private lemma pmlRightModeField_eq_diff (β σ : ℂ) (ℓ b : ℝ) (Uplus Uminus : (ℝ × ℝ) → Vec3C) :
    pmlRightModeField β σ ℓ b Uplus Uminus =
      fun y ↦
        (Complex.exp (-Complex.I * β * (1 + Complex.I * σ) * (b : ℂ)) *
            Complex.exp (Complex.I * β * (1 + Complex.I * σ) * (y 0 : ℂ))) • Uplus (y 1, y 2) -
          (Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ) +
              Complex.I * β * (1 + Complex.I * σ) * (b : ℂ)) *
            Complex.exp (Complex.I * (-β) * (1 + Complex.I * σ) * (y 0 : ℂ))) •
            Uminus (y 1, y 2) := by
  ext y i
  rw [pmlRightModeField_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.exp_add]
  conv_rhs => rw [← Complex.exp_add, ← Complex.exp_add]
  have e1 : -Complex.I * β * (1 + Complex.I * σ) * (b : ℂ) +
      Complex.I * β * (1 + Complex.I * σ) * (y 0 : ℂ) =
      Complex.I * β * (1 + Complex.I * σ) * ((y 0 - b : ℝ) : ℂ) := by push_cast; ring
  have e2 : 2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ) +
      Complex.I * β * (1 + Complex.I * σ) * (b : ℂ) +
      Complex.I * (-β) * (1 + Complex.I * σ) * (y 0 : ℂ) =
      2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ) +
        -Complex.I * β * (1 + Complex.I * σ) * ((y 0 - b : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2]

private lemma pmlStretchedCurl_sub_and_triple {s : ℂ} (hs : s ≠ 0) (β : ℂ) {σ : ℂ}
    (hσ : 1 + Complex.I * σ = s) (ℓ b : ℝ) {Uplus Uminus : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hUp : DifferentiableAt ℝ Uplus (x 1, x 2)) (hUm : DifferentiableAt ℝ Uminus (x 1, x 2))
    (hx : x 0 = b)
    (htr : Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal =
      Uminus (x 1, x 2) ⨯₃ realToComplexVec eXNormal)
    {κ : ℂ}
    (hcurP : (curl3DC (waveguideModeField β Uplus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
        realToComplexVec eXNormal =
      (Complex.I * κ) • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hcurM : (curl3DC (waveguideModeField (-β) Uminus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
        realToComplexVec eXNormal =
      (-Complex.I * κ) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal)) :
    (pmlStretchedCurl s (pmlRightModeField β σ ℓ b Uplus Uminus) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * κ * (1 + Complex.exp (2 * Complex.I * β * s * (ℓ : ℂ)))) •
        (Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal) := by
  let cP : ℂ := Complex.exp (-Complex.I * β * s * (b : ℂ))
  let cM : ℂ := Complex.exp (2 * Complex.I * β * s * (ℓ : ℂ) + Complex.I * β * s * (b : ℂ))
  let uP : Vec3R → Vec3C :=
    fun y ↦ (cP * Complex.exp (Complex.I * β * s * (y 0 : ℂ))) • Uplus (y 1, y 2)
  let uM : Vec3R → Vec3C :=
    fun y ↦ (cM * Complex.exp (Complex.I * (-β) * s * (y 0 : ℂ))) • Uminus (y 1, y 2)
  have heq : pmlRightModeField β σ ℓ b Uplus Uminus = fun y ↦ uP y - uM y := by
    rw [pmlRightModeField_eq_diff, hσ]
  have hduP : DifferentiableAt ℝ uP x := by
    rw [show uP = fun y ↦ cP • waveguideModeField (s * β) Uplus y by
      ext y; simp [uP, waveguideModeField_apply]; ring_nf]
    exact (differentiableAt_waveguideModeField (s * β) hUp).const_smul cP
  have hduM : DifferentiableAt ℝ uM x := by
    rw [show uM = fun y ↦ cM • waveguideModeField (s * (-β)) Uminus y by
      ext y; simp [uM, waveguideModeField_apply]; ring_nf]
    exact (differentiableAt_waveguideModeField (s * (-β)) hUm).const_smul cM
  have hsub : pmlStretchedCurl s (fun y ↦ uP y - uM y) x =
      pmlStretchedCurl s uP x - pmlStretchedCurl s uM x := by
    have hP' : ∀ j, DifferentiableAt ℝ (fun y ↦ uP y j) x := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp
        x hduP
    have hM' : ∀ j, DifferentiableAt ℝ (fun y ↦ uM y j) x := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp
        x hduM
    ext i
    match i with
    | 0 => simp [pmlStretchedCurl_def, partialDerivC_sub (hP' _) (hM' _)]; ring
    | 1 => simp [pmlStretchedCurl_def, partialDerivC_sub (hP' _) (hM' _)]; ring
    | 2 => simp [pmlStretchedCurl_def, partialDerivC_sub (hP' _) (hM' _)]; ring
  rw [heq, hsub, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  have hcP := pmlStretchedCurl_waveguide cP s β hs hUp (x := x)
  have hcM := pmlStretchedCurl_waveguide cM s (-β) hs hUm (x := x)
  rw [hcP, hcM, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hcurP, hcurM,
    waveguideModeField_apply, waveguideModeField_apply, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, ← htr]
  have eP : cP * Complex.exp (Complex.I * β * s * (x 0 : ℂ) - Complex.I * β * (x 0 : ℂ)) *
      Complex.exp (Complex.I * β * (x 0 : ℂ)) = 1 := by
    dsimp [cP]; rw [← Complex.exp_add, ← Complex.exp_add, hx]
    convert Complex.exp_zero; ring
  have eM : cM * Complex.exp (Complex.I * (-β) * s * (x 0 : ℂ) - Complex.I * (-β) * (x 0 : ℂ)) *
      Complex.exp (Complex.I * (-β) * (x 0 : ℂ)) =
      Complex.exp (2 * Complex.I * β * s * (ℓ : ℂ)) := by
    dsimp [cM]; rw [← Complex.exp_add, ← Complex.exp_add, hx]
    congr 1; ring
  rw [smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  linear_combination (Complex.I * κ) * eP - (-Complex.I * κ) * eM

private lemma pml_symbol_ratio_cancel {c β σ : ℂ} {ℓ : ℝ}
    (hden : 1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) ≠ 0) :
    -(c * (1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)))) =
      (-c * pmlModalFactor β σ (ℓ : ℂ)) *
        (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ))) := by
  let r : ℂ := Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ))
  rw [pmlModalFactor_def]
  change -(c * (1 + r)) = (-c * ((1 + r) / (1 - r))) * (1 - r)
  rw [mul_assoc, div_mul_cancel₀ _ hden]; ring

/-- Finite-PML stretched curl-trace identity (`\eqref{eq:lambdaPML-compact}`,
paper_SciComp.tex:688-717) for
TE modes at $x = b$. -/
theorem pmlStretchedCurl_pmlRightModeField_te {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam β ω μ₀ σ : ℂ} (hφ : IsNeumannEigenpair S ν φ lam)
    (hs : 1 + Complex.I * σ ≠ 0) (ℓ b : ℝ) {x : Vec3R}
    (hx : x 0 = b) (hxS : (x 1, x 2) ∈ S) :
    ((pmlStretchedCurl (1 + Complex.I * σ)
        (pmlRightModeField β σ ℓ b (teModeProfileE ω μ₀ lam φ) (teModeProfileE ω μ₀ lam φ)) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * β * (1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)))) •
        (teModeProfileE ω μ₀ lam φ (x 1, x 2) ⨯₃ realToComplexVec eXNormal)) ∧
    (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) ≠ 0 →
      -((pmlStretchedCurl (1 + Complex.I * σ)
          (pmlRightModeField β σ ℓ b (teModeProfileE ω μ₀ lam φ)
            (teModeProfileE ω μ₀ lam φ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal) =
        pmlModalSymbolTE β σ (ℓ : ℂ) •
          (pmlRightModeField β σ ℓ b (teModeProfileE ω μ₀ lam φ)
            (teModeProfileE ω μ₀ lam φ) x ⨯₃ realToComplexVec eXNormal)) := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, hC2, _⟩
  have hU : DifferentiableAt ℝ (teModeProfileE ω μ₀ lam φ) (x 1, x 2) := by
    have hp := hC2.contDiffAt (hS.mem_nhds hxS)
    rw [funext (teModeProfileE_def ω μ₀ lam φ)]
    exact differentiableAt_pi.mpr fun j ↦ match j with
      | 0 => differentiableAt_const 0
      | 1 => (differentiableAt_partialZ hp).const_mul _
      | 2 => (differentiableAt_partialY hp).const_mul _
  have hcurP :
      (curl3DC (waveguideModeField β (teModeProfileE ω μ₀ lam φ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (Complex.I * β) •
          (waveguideModeField β (teModeProfileE ω μ₀ lam φ) x ⨯₃ realToComplexVec eXNormal) := by
    simpa using prop_BC_TE_TM_te (s := 1) hφ (mem_waveguideDomain_iff.mpr hxS)
  have hcurM :
      (curl3DC (waveguideModeField (-β) (teModeProfileE ω μ₀ lam φ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (-Complex.I * β) •
          (waveguideModeField (-β) (teModeProfileE ω μ₀ lam φ) x ⨯₃ realToComplexVec eXNormal) := by
    simpa [neg_mul] using prop_BC_TE_TM_te (s := -1) hφ (mem_waveguideDomain_iff.mpr hxS)
  have hmain := pmlStretchedCurl_sub_and_triple hs β rfl ℓ b hU hU hx rfl hcurP hcurM
  refine ⟨hmain, fun hden ↦ ?_⟩
  rw [hmain, pmlRightModeField_interface_trace β σ ℓ b _ _ hx rfl, smul_smul, ← neg_smul,
    pmlModalSymbolTE_def]
  congr 1
  simpa [neg_mul] using pml_symbol_ratio_cancel (c := Complex.I * β) hden

/-- Finite-PML stretched curl-trace identity (`\eqref{eq:lambdaPML-compact}`,
paper_SciComp.tex:688-717) for
TEM modes at $x = b$. -/
theorem pmlStretchedCurl_pmlRightModeField_tem {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ψ : (ℝ × ℝ) → ℂ} (hψ : ContDiffOn ℝ 2 ψ S) (k σ : ℂ) (hs : 1 + Complex.I * σ ≠ 0)
    (ℓ b : ℝ) {x : Vec3R} (hx : x 0 = b) (hxS : (x 1, x 2) ∈ S) :
    ((pmlStretchedCurl (1 + Complex.I * σ)
        (pmlRightModeField k σ ℓ b (temModeProfileE ψ) (temModeProfileE ψ)) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * k * (1 + Complex.exp (2 * Complex.I * k * (1 + Complex.I * σ) * (ℓ : ℂ)))) •
        (temModeProfileE ψ (x 1, x 2) ⨯₃ realToComplexVec eXNormal)) ∧
    (1 - Complex.exp (2 * Complex.I * k * (1 + Complex.I * σ) * (ℓ : ℂ)) ≠ 0 →
      -((pmlStretchedCurl (1 + Complex.I * σ)
          (pmlRightModeField k σ ℓ b (temModeProfileE ψ) (temModeProfileE ψ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal) =
        pmlModalSymbolTEM k σ (ℓ : ℂ) •
          (pmlRightModeField k σ ℓ b (temModeProfileE ψ) (temModeProfileE ψ) x ⨯₃
            realToComplexVec eXNormal)) := by
  have hp := hψ.contDiffAt (hS.mem_nhds hxS)
  have hU : DifferentiableAt ℝ (temModeProfileE ψ) (x 1, x 2) := by
    rw [funext (temModeProfileE_def ψ)]
    exact differentiableAt_pi.mpr fun j ↦ match j with
      | 0 => differentiableAt_const 0
      | 1 => differentiableAt_partialY hp
      | 2 => differentiableAt_partialZ hp
  have hcurP :
      (curl3DC (waveguideModeField k (temModeProfileE ψ)) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (Complex.I * k) •
          (waveguideModeField k (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal) := by
    simpa using prop_BC_TE_TM_tem hS hψ 1 k (mem_waveguideDomain_iff.mpr hxS)
  have hcurM :
      (curl3DC (waveguideModeField (-k) (temModeProfileE ψ)) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-Complex.I * k) •
          (waveguideModeField (-k) (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal) := by
    simpa [neg_mul] using prop_BC_TE_TM_tem hS hψ (-1) k (mem_waveguideDomain_iff.mpr hxS)
  have hmain := pmlStretchedCurl_sub_and_triple hs k rfl ℓ b hU hU hx rfl hcurP hcurM
  refine ⟨hmain, fun hden ↦ ?_⟩
  rw [hmain, pmlRightModeField_interface_trace k σ ℓ b _ _ hx rfl, smul_smul, ← neg_smul,
    pmlModalSymbolTEM_def]
  congr 1
  simpa [neg_mul] using pml_symbol_ratio_cancel (c := Complex.I * k) hden

/-- Finite-PML stretched curl-trace identity (`\eqref{eq:lambdaPML-compact}`,
paper_SciComp.tex:688-717) for
TM modes at $x = b$. -/
theorem pmlStretchedCurl_pmlRightModeField_tm {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ}
    {lam β k σ : ℂ} (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0)
    (hβ_nz : β ≠ 0) (hβ : β ^ 2 = k ^ 2 - lam) (hs : 1 + Complex.I * σ ≠ 0)
    (ℓ b : ℝ) {x : Vec3R} (hx : x 0 = b) (hxS : (x 1, x 2) ∈ S) :
    ((pmlStretchedCurl (1 + Complex.I * σ)
        (pmlRightModeField β σ ℓ b
          (tmModeProfileE 1 β lam φ) (tmModeProfileE (-1) β lam φ)) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * (k ^ 2 / β) *
          (1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)))) •
        (tmModeProfileE 1 β lam φ (x 1, x 2) ⨯₃ realToComplexVec eXNormal)) ∧
    (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)) ≠ 0 →
      -((pmlStretchedCurl (1 + Complex.I * σ)
          (pmlRightModeField β σ ℓ b
            (tmModeProfileE 1 β lam φ) (tmModeProfileE (-1) β lam φ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal) =
        pmlModalSymbolTM k β σ (ℓ : ℂ) •
          (pmlRightModeField β σ ℓ b
            (tmModeProfileE 1 β lam φ) (tmModeProfileE (-1) β lam φ) x ⨯₃
            realToComplexVec eXNormal)) := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _⟩
  have hp := hC2.contDiffAt (hS.mem_nhds hxS)
  have hU : ∀ s : ℂ, DifferentiableAt ℝ (tmModeProfileE s β lam φ) (x 1, x 2) := fun s ↦ by
    rw [funext (tmModeProfileE_def s β lam φ)]
    exact differentiableAt_pi.mpr fun j ↦ match j with
      | 0 => (hp.differentiableAt (by norm_num)).const_mul s
      | 1 => (differentiableAt_partialY hp).const_mul _
      | 2 => (differentiableAt_partialZ hp).const_mul _
  have htr := tmModeProfileE_cross_eXNormal_pm_indep β lam φ (x 1, x 2)
  have hcurP :
      (curl3DC (waveguideModeField β (tmModeProfileE 1 β lam φ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (Complex.I * (k ^ 2 / β)) •
          (waveguideModeField β (tmModeProfileE 1 β lam φ) x ⨯₃ realToComplexVec eXNormal) := by
    simpa using prop_BC_TE_TM_tm (s := 1) hφ hlam hβ_nz hβ (mem_waveguideDomain_iff.mpr hxS)
  have hcurM :
      (curl3DC (waveguideModeField (-β) (tmModeProfileE (-1) β lam φ)) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (-Complex.I * (k ^ 2 / β)) •
          (waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) x ⨯₃
            realToComplexVec eXNormal) := by
    simpa [neg_mul] using prop_BC_TE_TM_tm (s := -1) hφ hlam hβ_nz hβ
      (mem_waveguideDomain_iff.mpr hxS)
  have hmain := pmlStretchedCurl_sub_and_triple hs β rfl ℓ b (hU 1) (hU (-1)) hx htr hcurP hcurM
  refine ⟨hmain, fun hden ↦ ?_⟩
  rw [hmain, pmlRightModeField_interface_trace β σ ℓ b _ _ hx htr, smul_smul, ← neg_smul,
    pmlModalSymbolTM_def]
  congr 1
  simpa [neg_mul] using pml_symbol_ratio_cancel (c := Complex.I * (k ^ 2 / β)) hden

private lemma tendsto_exp_linear_zero {c : ℂ} (hc : c.re < 0) :
    Filter.Tendsto (fun ℓ : ℝ ↦ Complex.exp (c * (ℓ : ℂ))) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun ℓ : ℝ ↦ ‖Complex.exp (c * (ℓ : ℂ))‖) = fun ℓ : ℝ ↦ Real.exp (c.re * ℓ) := by
    ext ℓ; rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [hnorm]
  have hmul : Filter.Tendsto (fun ℓ : ℝ ↦ c.re * ℓ) Filter.atTop Filter.atBot :=
    (Filter.tendsto_id.const_mul_atTop_of_neg hc).comp Filter.tendsto_id
  exact Real.tendsto_exp_atBot.comp hmul

/-- Convergence of the PML reflection factor `pmlModalFactor β σ ℓ` to `1` as $\ell \to +\infty$
under the attenuation condition $\mathrm{Re}(i\beta(1+i\sigma)) < 0$. -/
theorem tendsto_pmlModalFactor_atTop {β σ : ℂ}
    (hre : (Complex.I * β * (1 + Complex.I * σ)).re < 0) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalFactor β σ (ℓ : ℂ)) Filter.atTop (nhds 1) := by
  have hc : (2 * Complex.I * β * (1 + Complex.I * σ)).re < 0 := by
    rw [show 2 * Complex.I * β * (1 + Complex.I * σ) =
      ((2 : ℝ) : ℂ) * (Complex.I * β * (1 + Complex.I * σ)) by norm_num; ring]
    rw [Complex.re_ofReal_mul]; linarith
  have hexp : Filter.Tendsto
      (fun ℓ : ℝ ↦ Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)))
      Filter.atTop (nhds 0) :=
    tendsto_exp_linear_zero hc
  have hnum : Filter.Tendsto
      (fun ℓ : ℝ ↦ 1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hden : Filter.Tendsto
      (fun ℓ : ℝ ↦ 1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hdiv :
      Filter.Tendsto
        (fun ℓ : ℝ ↦
          (1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ))) /
            (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * (ℓ : ℂ))))
        Filter.atTop (nhds ((1 : ℂ) / 1)) :=
    hnum.div hden one_ne_zero
  simpa [pmlModalFactor_def] using hdiv

/-- Transparent infinite-PML limit for TE modes:
`pmlModalSymbolTE β σ ℓ → -i β` as $\ell \to +\infty$. -/
theorem tendsto_pmlModalSymbolTE_atTop {β σ : ℂ}
    (hre : (Complex.I * β * (1 + Complex.I * σ)).re < 0) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTE β σ (ℓ : ℂ)) Filter.atTop
      (nhds (-Complex.I * β)) := by
  simpa [funext (pmlModalSymbolTE_def β σ)] using
    tendsto_const_nhds.mul (tendsto_pmlModalFactor_atTop hre)

/-- Transparent infinite-PML limit for TM modes:
`pmlModalSymbolTM k β σ ℓ → -i k^2 / β` as $\ell \to +\infty$. -/
theorem tendsto_pmlModalSymbolTM_atTop {k β σ : ℂ}
    (hre : (Complex.I * β * (1 + Complex.I * σ)).re < 0) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTM k β σ (ℓ : ℂ)) Filter.atTop
      (nhds (-Complex.I * (k ^ 2 / β))) := by
  simpa [funext (pmlModalSymbolTM_def k β σ)] using
    tendsto_const_nhds.mul (tendsto_pmlModalFactor_atTop hre)

/-- Transparent infinite-PML limit for TEM modes:
`pmlModalSymbolTEM k σ ℓ → -i k` as $\ell \to +\infty$. -/
theorem tendsto_pmlModalSymbolTEM_atTop {k σ : ℂ}
    (hre : (Complex.I * k * (1 + Complex.I * σ)).re < 0) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTEM k σ (ℓ : ℂ)) Filter.atTop
      (nhds (-Complex.I * k)) := by
  simpa [funext (pmlModalSymbolTEM_def k σ)] using
    tendsto_const_nhds.mul (tendsto_pmlModalFactor_atTop hre)

/-- For nonzero physical wavenumbers $\beta \neq 0$ in the closed first quadrant
($\mathrm{Re}\,\beta \ge 0$, $\mathrm{Im}\,\beta \ge 0$) and positive PML damping $\sigma > 0$,
the attenuation exponent satisfies $\mathrm{Re}(i\beta(1 + i\sigma)) < 0$. -/
theorem re_I_mul_mul_one_add_I_mul_neg {β : ℂ} {σ : ℝ} (hσ : 0 < σ) (hβ_nz : β ≠ 0)
    (hre : 0 ≤ β.re) (him : 0 ≤ β.im) :
    (Complex.I * β * (1 + Complex.I * (σ : ℂ))).re < 0 := by
  have hval : (Complex.I * β * (1 + Complex.I * (σ : ℂ))).re = -β.im - σ * β.re := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  rw [hval]
  rcases eq_or_lt_of_le hre with hre0 | hre_pos
  · have him_ne : β.im ≠ 0 := by
      intro him0
      exact hβ_nz (Complex.ext_iff.mpr ⟨hre0.symm, him0⟩)
    have him_pos : 0 < β.im := lt_of_le_of_ne him him_ne.symm
    linarith [mul_nonneg hσ.le hre]
  · have hmul_pos : 0 < σ * β.re := mul_pos hσ hre_pos
    linarith

/-- Transparent infinite-PML limit for physical TE modes ($\sigma > 0$, $\beta \neq 0$,
$\mathrm{Re}\,\beta \ge 0$, $\mathrm{Im}\,\beta \ge 0$):
`pmlModalSymbolTE β (σ : ℂ) ℓ → -i β` as $\ell \to +\infty$. -/
theorem tendsto_pmlModalSymbolTE_atTop_of_physical {β : ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hβ_nz : β ≠ 0) (hre : 0 ≤ β.re) (him : 0 ≤ β.im) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTE β (σ : ℂ) (ℓ : ℂ)) Filter.atTop
      (nhds (-Complex.I * β)) :=
  tendsto_pmlModalSymbolTE_atTop (re_I_mul_mul_one_add_I_mul_neg hσ hβ_nz hre him)

/-- Transparent infinite-PML limit for physical TM modes ($\sigma > 0$, $\beta \neq 0$,
$\mathrm{Re}\,\beta \ge 0$, $\mathrm{Im}\,\beta \ge 0$):
`pmlModalSymbolTM k β (σ : ℂ) ℓ → -i k^2 / β` as $\ell \to +\infty$. -/
theorem tendsto_pmlModalSymbolTM_atTop_of_physical {k β : ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hβ_nz : β ≠ 0) (hre : 0 ≤ β.re) (him : 0 ≤ β.im) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTM k β (σ : ℂ) (ℓ : ℂ)) Filter.atTop
      (nhds (-Complex.I * (k ^ 2 / β))) :=
  tendsto_pmlModalSymbolTM_atTop (re_I_mul_mul_one_add_I_mul_neg hσ hβ_nz hre him)

/-- Transparent infinite-PML limit for physical TEM modes ($\sigma > 0$, $k \neq 0$,
$\mathrm{Re}\,k \ge 0$, $\mathrm{Im}\,k \ge 0$):
`pmlModalSymbolTEM k (σ : ℂ) ℓ → -i k` as $\ell \to +\infty$. -/
theorem tendsto_pmlModalSymbolTEM_atTop_of_physical {k : ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hk_nz : k ≠ 0) (hre : 0 ≤ k.re) (him : 0 ≤ k.im) :
    Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTEM k (σ : ℂ) (ℓ : ℂ)) Filter.atTop
      (nhds (-Complex.I * k)) :=
  tendsto_pmlModalSymbolTEM_atTop (re_I_mul_mul_one_add_I_mul_neg hσ hk_nz hre him)

end TransmissionOperators

end Papers.arxiv_2502_15548
