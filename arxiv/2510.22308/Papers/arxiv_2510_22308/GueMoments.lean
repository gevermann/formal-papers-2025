module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.Ensembles
public import Papers.arxiv_2510_22308.GaussianBijections

import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# GUE Moments and Orientable Ribbon Graph Genus Expansions

Formalization of the Gaussian unitary ensemble (GUE) trace moments and orientable ribbon-graph
genus expansion from Section 1.1 and their order `1/N²` toroidal non-crossing annular pairing
asymptotics from Section 2.2 of Rahman, Munoz George, and Mingo (`arXiv:2510.22308v1`,
2025-10-25).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- **Orientable Ribbon-Graph Partitioning & Base Counts**:
  `perfectMatchingEquivSigmaOrientable`, `card_orientableRibbonGraphs_zero`,
  `card_ncTorusPairing_two`.
- **GUE Moments & Orientable Genus Expansion**:
  `gueMoment`, `gueMoment_def`, `gueMoment_zero`, `gueMoment_of_odd`,
  `gueMoment_eq_sum_perfectMatching`, `gueMoment_eq_sum_orientableRibbonGraphs`,
  `gueMoment_genus_expansion`.
- **GUE Order `1/N²` Expansion**:
  `gueMoment_eq_catalan_add_torus_add_remainder`, `isBigO_gueMoment_sub_leading`,
  `normalized_scaled_gueMoment_eq`, `isBigO_normalized_scaled_gueMoment_sub_leading`.
- **Concrete GUE Moment Benchmarks**:
  `gueMoment_two`, `gueMoment_four`.

## Formalization notes

- The permutation encoding `orientableRibbonGraphs g n` requires `0 < n` (since
  `orientableRibbonGraphs 0 0 = ∅` whereas `Tr(H ^ 0) = N`), so the genus expansions carry the
  explicit guard `0 < n`, while `gueMoment_zero` records the `n = 0` identity `Tr(I_N) = N`
  separately.

## Source correspondence

- `arXiv:2510.22308v1`:
  - `\eqref{eq3}`–`\eqref{eq6}` (lines 143–158): `gueMoment`, `gueMoment_of_odd`,
    `gueMoment_eq_sum_perfectMatching`.
  - `\label{prop1}` and Remark 2 (lines 187–196): `gueMoment_eq_sum_orientableRibbonGraphs`,
    `gueMoment_genus_expansion`, `card_orientableRibbonGraphs_zero`.
  - `\label{s2.2}` (lines 535–545): `gueMoment_eq_catalan_add_torus_add_remainder`,
    `isBigO_gueMoment_sub_leading`, `normalized_scaled_gueMoment_eq`,
    `isBigO_normalized_scaled_gueMoment_sub_leading`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Asymptotics Filter Finset MeasureTheory
open scoped BigOperators

/-! ### 1. Combinatorial Orbit-Counting and Orientable Ribbon Graph Helpers -/

section Helpers

private lemma inv_eq_self_of_isPerfectMatching {α : Type*} {σ : Equiv.Perm α}
    (hσ : TauCeti.IsPerfectMatching σ) : σ⁻¹ = σ :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by change σ (σ x) = x; exact hσ.apply_apply x)

private lemma sum_ite_forall_apply_eq_pow_orbitCount {R : Type*} [Semiring R]
    (N n : ℕ) (σ : Equiv.Perm (Fin n))
    [DecidablePred fun i : Fin n → Fin N ↦ ∀ u, i u = i (σ u)] :
    (∑ i : Fin n → Fin N, if ∀ u : Fin n, i u = i (σ u) then (1 : R) else 0) =
      (N : R) ^ TauCeti.orbitCount σ := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  have hzpow : ∀ (i : Fin n → Fin N), (∀ u : Fin n, i u = i (σ u)) →
      ∀ (k : ℤ) (u : Fin n), i ((σ ^ k) u) = i u := fun i hi k ↦ by
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih (σ u), ← hi u]
    | pred k ih =>
      intro u
      have hstep : σ ((σ ^ (-(k : ℤ) - 1)) u) = (σ ^ (-(k : ℤ))) u := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
          show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
      rw [hi ((σ ^ (-(k : ℤ) - 1)) u), hstep, ih u]
  let e : {i : Fin n → Fin N // ∀ u : Fin n, i u = i (σ u)} ≃ (Q → Fin N) :=
    { toFun := fun ⟨i, hi⟩ ↦ Quotient.lift i fun u v ⟨k, hk⟩ ↦ by
        subst hk
        exact (hzpow i hi k u).symm
      invFun := fun f ↦ ⟨fun u ↦ f (Quotient.mk _ u),
        fun u ↦ congrArg f (Quotient.sound ⟨1, rfl⟩)⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun u ↦ rfl)
      right_inv := fun f ↦ funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  calc
    (∑ i : Fin n → Fin N, if ∀ u : Fin n, i u = i (σ u) then (1 : R) else 0)
      = ((Finset.univ.filter fun i : Fin n → Fin N ↦ ∀ u : Fin n, i u = i (σ u)).card : R) := by
          simp
    _ = (Fintype.card {i : Fin n → Fin N // ∀ u : Fin n, i u = i (σ u)} : R) := by
          rw [Fintype.card_subtype]
    _ = (Fintype.card (Q → Fin N) : R) := by rw [Fintype.card_congr e]
    _ = (N : R) ^ TauCeti.orbitCount σ := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Nat.card_eq_fintype_card,
            ← TauCeti.orbitCount_def]

private lemma sigma_fin_subtype_ext {α : Type*} {m : ℕ} {P : ℕ → Set α}
    {x₁ x₂ : Σ k : Fin m, P k.1} (h1 : x₁.1.1 = x₂.1.1) (h2 : x₁.2.1 = x₂.2.1) :
    x₁ = x₂ := by
  rcases x₁ with ⟨⟨k₁, hk₁⟩, ⟨a₁, ha₁⟩⟩
  rcases x₂ with ⟨⟨k₂, hk₂⟩, ⟨a₂, ha₂⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Equivalence partitioning perfect matchings on `Fin n` (`0 < n`) by orientable ribbon-graph
genus `g ≤ n / 4`. -/
@[expose] noncomputable def perfectMatchingEquivSigmaOrientable {n : ℕ} (hn : 0 < n) :
    TauCeti.PerfectMatching (Fin n) ≃
      Σ g : Fin (n / 4 + 1), orientableRibbonGraphs g.1 n where
  toFun π :=
    let g := (ribbonSurfaceModel (isLocallyOrientableRibbonGraph_embedOrientable hn π.2)).genus
    have hg : π.1 ∈ orientableRibbonGraphs g n :=
      (genus_ribbonSurfaceModel_orientable hn π.2).2.2.2.mp rfl
    have h2g : 2 * g ≤ n / 2 := two_mul_le_div_two_of_mem_orientableRibbonGraphs hg
    ⟨⟨g, by omega⟩, ⟨π.1, hg⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨g, hg⟩, ⟨π, hπ⟩⟩
    have hgen :
        (ribbonSurfaceModel
          (isLocallyOrientableRibbonGraph_embedOrientable hn hπ.1)).genus = g :=
      (genus_ribbonSurfaceModel_orientable hn hπ.1).2.2.2.mpr hπ
    exact sigma_fin_subtype_ext (P := fun k ↦ orientableRibbonGraphs k n) hgen rfl

/-- For even `n > 0`, the number of genus-`0` orientable ribbon graphs on `n` half-edges equals
the `(n / 2)`-th Catalan number. -/
theorem card_orientableRibbonGraphs_zero {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Fintype.card (orientableRibbonGraphs 0 n) = catalan (n / 2) := by
  have hm : 0 < n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  have h2m : n = 2 * (n / 2) := by obtain ⟨m, rfl⟩ := heven; omega
  conv_lhs => rw [h2m]
  exact card_orientableRibbonGraphs_zero_eq_catalan hm

private lemma card_orientableRibbonGraphs_one_two :
    Fintype.card (orientableRibbonGraphs 1 2) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_⟩
  have hle := two_mul_le_div_two_of_mem_orientableRibbonGraphs hπ
  omega

/-- At `n = 2`, there are no toroidal non-crossing annular pairings. -/
theorem card_ncTorusPairing_two : Fintype.card (ncTorusPairing 2) = 0 := by
  rw [← card_orientableRibbonGraphs_one 2, card_orientableRibbonGraphs_one_two]

private lemma inv_pow_mul_sum_nat_sub_eq_div_pow_mul_sum_zpow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (N m d c : ℕ) (hm : 0 < m) (s : Finset ℕ) (f : ℕ → 𝕜) (hs : ∀ k ∈ s, d * k ≤ m) :
    (c : 𝕜)⁻¹ ^ m * ∑ k ∈ s, (N : 𝕜) ^ (m + 1 - d * k) * f k =
      ((N : 𝕜) / (c : 𝕜)) ^ m * ∑ k ∈ s, (N : 𝕜) ^ (1 - (d : ℤ) * k) * f k := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.cast_zero, zero_div, zero_pow hm.ne', zero_mul]; rw [mul_eq_zero]; right
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hexp : m + 1 - d * k ≠ 0 := by have := hs k hk; omega
      simp [zero_pow hexp]
  · have hNk : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [div_pow, inv_pow, div_eq_mul_inv, mul_comm ((N : 𝕜) ^ m), mul_assoc]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdk : d * k ≤ m + 1 := (hs k hk).trans (Nat.le_succ m)
    have hexp : ((m : ℤ) + (1 - (d : ℤ) * (k : ℤ))) = (m + 1 - d * k : ℕ) := by omega
    have hNpow : (N : 𝕜) ^ m * (N : 𝕜) ^ (1 - (d : ℤ) * (k : ℤ)) = (N : 𝕜) ^ (m + 1 - d * k) := by
      rw [← zpow_natCast (N : 𝕜) m, ← zpow_add₀ hNk, hexp, zpow_natCast]
    rw [← mul_assoc ((N : 𝕜) ^ m), hNpow]

private lemma isBigO_sum_mul_zpow {𝕜 : Type*} [NormedField 𝕜]
    (hcast : ∀ N : ℕ, ‖(N : 𝕜)‖ = (N : ℝ)) (s : Finset ℕ) (c : ℕ → 𝕜) (e : ℕ → ℤ)
    (p m₀ : ℤ) (hm : ∀ k ∈ s, m₀ ≤ e k) {f : ℕ → 𝕜}
    (hf : ∀ N : ℕ, 1 ≤ N → f N = ∑ k ∈ s, c k * (N : 𝕜) ^ (p - e k)) :
    f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (p - m₀) := by
  refine Asymptotics.IsBigO.of_bound (∑ k ∈ s, ‖c k‖) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [hf N hN, Real.norm_of_nonneg (zpow_nonneg hN_pos.le _), Finset.sum_mul]
  refine (norm_sum_le s fun k ↦ c k * (N : 𝕜) ^ (p - e k)).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_zpow, hcast N]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hN_ge1 (by linarith [hm k hk]))
    (norm_nonneg _)

private lemma isBigO_div_pow_mul_sum_zpow {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    (hcast : ∀ N : ℕ, ‖(N : 𝕜)‖ = (N : ℝ)) (m c : ℕ) (s : Finset ℕ) (coeff : ℕ → 𝕜)
    (e : ℕ → ℤ) (m₀ : ℤ) (hm : ∀ k ∈ s, m₀ ≤ e k) {f : ℕ → 𝕜}
    (hf : ∀ N : ℕ, 1 ≤ N →
      f N = ((N : 𝕜) / (c : 𝕜)) ^ m * ∑ k ∈ s, (N : 𝕜) ^ (1 - e k) * coeff k) :
    f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ ((m : ℤ) + 1 - m₀) := by
  refine isBigO_sum_mul_zpow hcast s (fun k ↦ (c : 𝕜)⁻¹ ^ m * coeff k) e ((m : ℤ) + 1) m₀ hm
    fun N hN ↦ ?_
  have hNk : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hf N hN, div_pow, inv_pow, div_eq_mul_inv, mul_comm ((N : 𝕜) ^ m), mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (N : 𝕜) ^ (m : ℤ) * (N : 𝕜) ^ (1 - e k) = (N : 𝕜) ^ (((m : ℤ) + 1) - e k) := by
    rw [← zpow_add₀ hNk]; ring_nf
  rw [← zpow_natCast (N : 𝕜) m]
  calc
    ((c : 𝕜) ^ m)⁻¹ * ((N : 𝕜) ^ (m : ℤ) * ((N : 𝕜) ^ (1 - e k) * coeff k))
      = ((c : 𝕜) ^ m)⁻¹ * coeff k * ((N : 𝕜) ^ (m : ℤ) * (N : 𝕜) ^ (1 - e k)) := by ring
    _ = ((c : 𝕜) ^ m)⁻¹ * coeff k * (N : 𝕜) ^ (((m : ℤ) + 1) - e k) := by rw [hpow]

end Helpers

/-! ### 2. GUE Moments and Genus Expansion -/

section GUEMoments

/-- The `n`-th spectral moment `𝔼 Tr(H ^ n)` of an `N × N` GUE matrix. -/
noncomputable def gueMoment (N n : ℕ) : ℂ :=
  ∫ H : Matrix (Fin N) (Fin N) ℂ, (H ^ n).trace ∂(gueMeasure N)

/-- Definitional formula for `gueMoment`. -/
theorem gueMoment_def (N n : ℕ) :
    gueMoment N n = ∫ H : Matrix (Fin N) (Fin N) ℂ, (H ^ n).trace ∂(gueMeasure N) := by
  rfl

/-- At `n = 0`, the GUE trace moment equals `N`. -/
@[simp]
theorem gueMoment_zero (N : ℕ) : gueMoment N 0 = N := by
  rw [gueMoment_def]
  simp [Matrix.trace_one, integral_const]

/-- Odd GUE trace moments vanish identically. -/
theorem gueMoment_of_odd {N n : ℕ} (hn : Odd n) : gueMoment N n = 0 := by
  rw [gueMoment_def]
  simp_rw [Matrix.trace_pow_eq_sum_prod _ hn.pos.ne']
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_gue_entry N Finset.univ i (fun u ↦ i (finRotate n u))]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_prod_gue_entry_of_odd hn i (fun u ↦ i (finRotate n u))

/-- For `0 < n`, the GUE trace moment expands over perfect matchings `π` on `Fin n` weighted by
`N ^ orbitCount (π⁻¹ * finRotate n)`. -/
theorem gueMoment_eq_sum_perfectMatching {N n : ℕ} (hn : 0 < n) :
    gueMoment N n = (2 : ℂ)⁻¹ ^ (n / 2) *
      ∑ π : TauCeti.PerfectMatching (Fin n),
        (N : ℂ) ^ TauCeti.orbitCount (π.1⁻¹ * finRotate n) := by
  classical
  rw [gueMoment_def]
  simp_rw [Matrix.trace_pow_eq_sum_prod _ hn.ne']
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_gue_entry N Finset.univ i (fun u ↦ i (finRotate n u))]
  simp_rw [integral_prod_gue_entry_rotate, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hrew : (∑ i : Fin n → Fin N, if ∀ u : Fin n, i u = i (finRotate n (π.1 u)) then
      (1 : ℂ) else 0) =
      ∑ i : Fin n → Fin N, if ∀ u : Fin n, i u = i ((finRotate n * π.1) u) then 1 else 0 := rfl
  rw [hrew, sum_ite_forall_apply_eq_pow_orbitCount]
  have hinv : π.1⁻¹ = π.1 := inv_eq_self_of_isPerfectMatching π.2
  rw [TauCeti.orbitCount_mul_comm, hinv]

/-- Polynomial genus expansion of GUE moments (valid for all `N : ℕ` including `N = 0` whenever
`0 < n` and `n` is even). -/
theorem gueMoment_eq_sum_orientableRibbonGraphs {N n : ℕ} (hn : 0 < n) (_heven : Even n) :
    gueMoment N n = (2 : ℂ)⁻¹ ^ (n / 2) *
      ∑ g ∈ Finset.range (n / 4 + 1),
        (N : ℂ) ^ (n / 2 + 1 - 2 * g) * (Fintype.card (orientableRibbonGraphs g n) : ℂ) := by
  rw [gueMoment_eq_sum_perfectMatching hn]
  congr 1
  rw [Fintype.sum_equiv (perfectMatchingEquivSigmaOrientable hn)
    (fun π : TauCeti.PerfectMatching (Fin n) ↦ (N : ℂ) ^ TauCeti.orbitCount (π.1⁻¹ * finRotate n))
    (fun x ↦ (N : ℂ) ^ TauCeti.orbitCount (x.2.1⁻¹ * finRotate n)) fun _ ↦ rfl]
  rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (n := n / 4 + 1) fun g ↦
    ∑ π : orientableRibbonGraphs g n, (N : ℂ) ^ TauCeti.orbitCount (π.1⁻¹ * finRotate n)]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg_le : 2 * g ≤ n / 2 := by rw [Finset.mem_range] at hg; omega
  have hterm : ∀ π : orientableRibbonGraphs g n,
      (N : ℂ) ^ TauCeti.orbitCount (π.1⁻¹ * finRotate n) = (N : ℂ) ^ (n / 2 + 1 - 2 * g) :=
    fun π ↦ by rw [(mem_orientableRibbonGraphs_iff_sub (by omega)).mp π.2 |>.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- GUE moment genus expansion in Laurent form: for even `n > 0` and any `N : ℕ`,
`gueMoment N n = (N / 2) ^ (n / 2) * ∑ g ≤ n / 4, N ^ (1 - 2 * g) * |orientableRibbonGraphs g n|`.
-/
theorem gueMoment_genus_expansion {N n : ℕ} (hn : 0 < n) (heven : Even n) :
    gueMoment N n = ((N : ℂ) / 2) ^ (n / 2) *
      ∑ g ∈ Finset.range (n / 4 + 1),
        (N : ℂ) ^ (1 - 2 * (g : ℤ)) * (Fintype.card (orientableRibbonGraphs g n) : ℂ) := by
  rw [gueMoment_eq_sum_orientableRibbonGraphs hn heven]
  have hm : 0 < n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  simpa using inv_pow_mul_sum_nat_sub_eq_div_pow_mul_sum_zpow (𝕜 := ℂ) N (n / 2) 2 2 hm
    (Finset.range (n / 4 + 1)) (fun g ↦ (Fintype.card (orientableRibbonGraphs g n) : ℂ))
    fun g hg ↦ by rw [Finset.mem_range] at hg; omega

/-- Exact `1/N²` decomposition of the GUE moment in terms of the Catalan leading term and toroidal
non-crossing annular pairings `ncTorusPairing n` (for even `n > 0`). -/
theorem gueMoment_eq_catalan_add_torus_add_remainder {N n : ℕ}
    (hn : 0 < n) (heven : Even n) :
    gueMoment N n =
      (catalan (n / 2) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 + 1) +
      (Fintype.card (ncTorusPairing n) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 - 1) +
      ((N : ℂ) / 2) ^ (n / 2) *
        ∑ g ∈ (Finset.range (n / 4 + 1)).filter (2 ≤ ·),
          (N : ℂ) ^ (1 - 2 * (g : ℤ)) * (Fintype.card (orientableRibbonGraphs g n) : ℂ) := by
  have hm : 0 < n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  have hsplit : ∀ f : ℕ → ℂ, (n = 2 → f 1 = 0) →
      (∑ g ∈ Finset.range (n / 4 + 1), f g) =
        f 0 + f 1 + ∑ g ∈ (Finset.range (n / 4 + 1)).filter (2 ≤ ·), f g := by
    intro f hf1
    rcases eq_or_ne n 2 with rfl | hn2
    · have hfilt : (Finset.range (2 / 4 + 1)).filter (2 ≤ ·) = ∅ := by decide
      rw [hfilt, Finset.sum_empty, add_zero, hf1 rfl, add_zero, show 2 / 4 + 1 = 1 by decide,
        Finset.sum_range_one]
    · have hge4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
      have h0 : 0 ∈ Finset.range (n / 4 + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (n / 4 + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hfilt : ((Finset.range (n / 4 + 1)).erase 0).erase 1 =
          (Finset.range (n / 4 + 1)).filter (2 ≤ ·) := by
        ext g
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1, hfilt, add_assoc]
  rw [gueMoment_eq_sum_orientableRibbonGraphs hn heven]
  rw [hsplit (fun g ↦ (N : ℂ) ^ (n / 2 + 1 - 2 * g) *
      (Fintype.card (orientableRibbonGraphs g n) : ℂ)) (fun hn2 ↦ by
    subst hn2; rw [card_orientableRibbonGraphs_one_two]; simp)]
  rw [mul_add, mul_add, card_orientableRibbonGraphs_zero hn heven,
    card_orientableRibbonGraphs_one n]
  have hterm0 : (2 : ℂ)⁻¹ ^ (n / 2) *
      ((N : ℂ) ^ (n / 2 + 1 - 2 * 0) * (catalan (n / 2) : ℂ)) =
      (catalan (n / 2) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 + 1) := by
    rw [mul_zero, Nat.sub_zero, inv_pow, div_eq_mul_inv]
    ring
  have hterm1 : (2 : ℂ)⁻¹ ^ (n / 2) *
      ((N : ℂ) ^ (n / 2 + 1 - 2 * 1) * (Fintype.card (ncTorusPairing n) : ℂ)) =
      (Fintype.card (ncTorusPairing n) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 - 1) := by
    rw [mul_one, show n / 2 + 1 - 2 = n / 2 - 1 by omega, inv_pow, div_eq_mul_inv]
    ring
  have hrem := inv_pow_mul_sum_nat_sub_eq_div_pow_mul_sum_zpow (𝕜 := ℂ) N (n / 2) 2 2 hm
    ((Finset.range (n / 4 + 1)).filter (2 ≤ ·))
    (fun g ↦ (Fintype.card (orientableRibbonGraphs g n) : ℂ))
    fun g hg ↦ by have hg_lt := Finset.mem_range.mp (Finset.mem_filter.mp hg).1; omega
  rw [hterm0, hterm1]
  simpa using congrArg ((catalan (n / 2) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 + 1) +
    (Fintype.card (ncTorusPairing n) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 - 1) + ·) hrem

/-- Unscaled `1/N²` GUE asymptotic: subtracting the genus-0 and genus-1 terms leaves
`O(N ^ (n / 2 - 3))`. -/
theorem isBigO_gueMoment_sub_leading {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      gueMoment N n -
        ((catalan (n / 2) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 + 1) +
         (Fintype.card (ncTorusPairing n) : ℂ) / (2 : ℂ) ^ (n / 2) *
           (N : ℂ) ^ (n / 2 - 1))) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ((n / 2 : ℤ) - 3) := by
  have h := isBigO_div_pow_mul_sum_zpow (𝕜 := ℂ) (fun N ↦ Complex.norm_natCast N)
    (n / 2) 2 ((Finset.range (n / 4 + 1)).filter (2 ≤ ·))
    (fun g ↦ (Fintype.card (orientableRibbonGraphs g n) : ℂ))
    (fun g ↦ 2 * (g : ℤ)) 4
    (fun g hg ↦ by have hg2 := (Finset.mem_filter.mp hg).2; omega)
    (f := fun N : ℕ ↦
      gueMoment N n -
        ((catalan (n / 2) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 + 1) +
         (Fintype.card (ncTorusPairing n) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 - 1)))
    fun N _ ↦ by
      rw [gueMoment_eq_catalan_add_torus_add_remainder hn heven, add_sub_cancel_left,
        Nat.cast_ofNat]
  simpa [show ((n / 2 : ℤ) + 1 - 4) = (n / 2 : ℤ) - 3 by omega] using h

/-- Normalized trace of the scaled GUE matrix `√(2 / N) • H` for `N ≠ 0` and even `n > 0`,
splitting out the Catalan leading term and toroidal pairing `1/N²` term. -/
theorem normalized_scaled_gueMoment_eq {N n : ℕ} (hN : N ≠ 0) (hn : 0 < n) (heven : Even n) :
    (N : ℂ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℂ,
        ((((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) • H) ^ n).trace ∂(gueMeasure N) =
      (catalan (n / 2) : ℂ) +
        (Fintype.card (ncTorusPairing n) : ℂ) / (N : ℂ) ^ 2 +
        ∑ g ∈ (Finset.range (n / 4 + 1)).filter (2 ≤ ·),
          (Fintype.card (orientableRibbonGraphs g n) : ℂ) / (N : ℂ) ^ (2 * g) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have htrace : ∀ H : Matrix (Fin N) (Fin N) ℂ,
      ((((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) • H) ^ n).trace =
        ((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) ^ n * (H ^ n).trace := fun H ↦ by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  have hm2 : n = 2 * (n / 2) := by obtain ⟨m, rfl⟩ := heven; omega
  have hc_pow : ((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) ^ n = (2 / (N : ℂ)) ^ (n / 2) := by
    conv_lhs => rw [hm2, pow_mul]
    have hsq : ((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) ^ 2 = 2 / (N : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    rw [hsq]
  simp_rw [htrace, integral_const_mul, ← gueMoment_def, hc_pow]
  rw [gueMoment_eq_catalan_add_torus_add_remainder hn heven]
  have hcancel : (2 / (N : ℂ)) ^ (n / 2) * ((N : ℂ) / 2) ^ (n / 2) = 1 := by
    rw [← mul_pow]
    have h1 : (2 / (N : ℂ)) * ((N : ℂ) / 2) = 1 := by field_simp [hNc]
    rw [h1, one_pow]
  have hpow0 : (N : ℂ)⁻¹ * ((2 / (N : ℂ)) ^ (n / 2) *
      ((catalan (n / 2) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 + 1))) =
      (catalan (n / 2) : ℂ) := by
    rw [pow_succ, div_pow]
    field_simp [hNc]
  have hpow1 : (N : ℂ)⁻¹ * ((2 / (N : ℂ)) ^ (n / 2) *
      ((Fintype.card (ncTorusPairing n) : ℂ) / (2 : ℂ) ^ (n / 2) * (N : ℂ) ^ (n / 2 - 1))) =
      (Fintype.card (ncTorusPairing n) : ℂ) / (N : ℂ) ^ 2 := by
    rcases eq_or_ne n 2 with rfl | hn2
    · rw [card_ncTorusPairing_two]; simp
    · have hge2 : 2 ≤ n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
      have hn_eq : n / 2 = (n / 2 - 1) + 1 := by omega
      have hpow_split :
          (2 / (N : ℂ)) ^ (n / 2) = (2 / (N : ℂ)) ^ (n / 2 - 1) * (2 / (N : ℂ)) := by
        rw [← pow_succ, ← hn_eq]
      rw [hpow_split, div_pow]
      field_simp [hNc]
      rw [← pow_succ, ← hn_eq, mul_comm]
  have hpow_rem : (N : ℂ)⁻¹ * ((2 / (N : ℂ)) ^ (n / 2) * (((N : ℂ) / 2) ^ (n / 2) *
      ∑ g ∈ (Finset.range (n / 4 + 1)).filter (2 ≤ ·),
        (N : ℂ) ^ (1 - 2 * (g : ℤ)) * (Fintype.card (orientableRibbonGraphs g n) : ℂ))) =
      ∑ g ∈ (Finset.range (n / 4 + 1)).filter (2 ≤ ·),
        (Fintype.card (orientableRibbonGraphs g n) : ℂ) / (N : ℂ) ^ (2 * g) := by
    rw [← mul_assoc ((2 / (N : ℂ)) ^ (n / 2)), hcancel, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hNc]
    have hexp : (-1 : ℤ) + (1 - 2 * (g : ℤ)) = -((2 * g : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [mul_add ((2 / (N : ℂ)) ^ (n / 2)), mul_add ((2 / (N : ℂ)) ^ (n / 2)),
    mul_add ((N : ℂ)⁻¹), mul_add ((N : ℂ)⁻¹), hpow0, hpow1, hpow_rem]

/-- Normalized scaled GUE `1/N²` asymptotic: subtracting the leading Catalan and toroidal terms
leaves `O(N⁻⁴)`. -/
theorem isBigO_normalized_scaled_gueMoment_sub_leading {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      (N : ℂ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℂ,
          ((((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) • H) ^ n).trace ∂(gueMeasure N) -
        ((catalan (n / 2) : ℂ) +
          (Fintype.card (ncTorusPairing n) : ℂ) / (N : ℂ) ^ 2)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-4 : ℤ) := by
  have h := isBigO_sum_mul_zpow (𝕜 := ℂ) (fun N ↦ Complex.norm_natCast N)
    ((Finset.range (n / 4 + 1)).filter (2 ≤ ·))
    (fun g ↦ (Fintype.card (orientableRibbonGraphs g n) : ℂ))
    (fun g ↦ 2 * (g : ℤ)) 0 4
    (fun g hg ↦ by have hg2 := (Finset.mem_filter.mp hg).2; omega)
    (f := fun N : ℕ ↦
      (N : ℂ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℂ,
          ((((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) • H) ^ n).trace ∂(gueMeasure N) -
        ((catalan (n / 2) : ℂ) +
          (Fintype.card (ncTorusPairing n) : ℂ) / (N : ℂ) ^ 2))
    fun N hN ↦ by
      rw [normalized_scaled_gueMoment_eq (by omega) hn heven, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [div_eq_mul_inv, ← zpow_natCast (N : ℂ) (2 * g), ← zpow_neg, Nat.cast_mul,
        Nat.cast_ofNat, zero_sub]
  simpa using h

end GUEMoments

/-! ### 3. Concrete GUE Moment Benchmarks (`n = 2` and `n = 4`) -/

section Benchmarks

/-- Concrete GUE second-moment formula: `𝔼 Tr(H ^ 2) = N ^ 2 / 2`. -/
theorem gueMoment_two (N : ℕ) : gueMoment N 2 = (N : ℂ) ^ 2 / 2 := by
  rw [gueMoment_eq_catalan_add_torus_add_remainder (by decide : 0 < 2) even_two]
  have hfilt : (Finset.range (2 / 4 + 1)).filter (2 ≤ ·) = ∅ := by decide
  rw [hfilt, Finset.sum_empty, mul_zero, add_zero, card_ncTorusPairing_two]
  norm_num [catalan]
  ring

/-- Concrete GUE fourth-moment formula: `𝔼 Tr(H ^ 4) = N ^ 3 / 2 + N / 4`. -/
theorem gueMoment_four (N : ℕ) : gueMoment N 4 = (N : ℂ) ^ 3 / 2 + (N : ℂ) / 4 := by
  have hsum : Fintype.card (TauCeti.PerfectMatching (Fin 4)) =
      Fintype.card (orientableRibbonGraphs 0 4) + Fintype.card (orientableRibbonGraphs 1 4) := by
    rw [Fintype.card_congr (perfectMatchingEquivSigmaOrientable (by decide : 0 < 4)),
      Fintype.card_sigma, Fin.sum_univ_two]
    rfl
  have hpm : Fintype.card (TauCeti.PerfectMatching (Fin 4)) = 3 := by
    rw [TauCeti.card_perfectMatching (Fin 4) (m := 2) (by decide)]
    decide
  have h0 : Fintype.card (orientableRibbonGraphs 0 4) = 2 := by
    rw [card_orientableRibbonGraphs_zero (by decide : 0 < 4) (by decide : Even 4)]
    norm_num [catalan]
  have hcard : Fintype.card (ncTorusPairing 4) = 1 := by
    rw [← card_orientableRibbonGraphs_one 4]
    omega
  rw [gueMoment_eq_catalan_add_torus_add_remainder (by decide : 0 < 4) (by decide : Even 4)]
  have hfilt : (Finset.range (4 / 4 + 1)).filter (2 ≤ ·) = ∅ := by decide
  rw [hfilt, Finset.sum_empty, mul_zero, add_zero, hcard]
  norm_num [catalan]
  ring

end Benchmarks

end Papers.arxiv_2510_22308
