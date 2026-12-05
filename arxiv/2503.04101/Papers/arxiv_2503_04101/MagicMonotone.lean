module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.BarnesWallMinimal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barnes–Wall Magic Monotone `𝒩`, Approximate Monotone `𝒩_δ`, and Core Properties

This module formalizes Section 4.1 (`main.tex:496-595`) core definitions and algebraic properties:
- `bwNorm` (`𝒩`, Definition `main.tex:496-501`), `approxBwNorm` (`𝒩_δ`, Definition
  `main.tex:503-510`), and `IsPropMinimal` (Definition `main.tex:515-517`).
- Lemma `main.tex:519-521`: literal counterexample `lem_bwNorm_fin_literal_counterexample`
  and sharp repair `bwNorm_lt_top_iff_ratios_mem_gaussianField`.
- `lem_gcd_prop_min` (`main.tex:531-533`): gcd characterization of proportional minimality.
- Theorem `thm_magic_props` (`main.tex:210-222, 548-595`) properties (i)–(iv) and (vii):
  Clifford invariance (`bwNorm_clifford`, `approxBwNorm_clifford`), faithfulness (`one_le_bwNorm`,
  `bwNorm_eq_one_iff_isStabilizerStateUpToPhase`), multiplicativity (`bwNorm_tensorState`,
  `bwNorm_tensorPower`, `bwNorm_tensorPower_exp_growth`), and `ℤ[i] / (1+i)^n` integrality
  (`bwNorm_eq_top_or_gaussianInt_div`).
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset

/-! ### Definitions of `𝒩`, `𝒩_δ`, and Proportional Minimality (`main.tex:496-517`) -/

/-- The Barnes–Wall norm `𝒩(|φ⟩) = inf { ‖c φ‖² : c ∈ ℂ*, c φ ∈ BW_n }` in `ℝ≥0∞`
(`main.tex:496-501`). Equals `⊤` iff no nonzero scalar multiple of `φ` lies in `BW_n`. -/
noncomputable def bwNorm {n : ℕ} (φ : Qubits n) : ENNReal :=
  ⨅ c : { c : ℂ // c ≠ 0 ∧ c • φ ∈ barnesWallLattice n }, ENNReal.ofReal (‖c.1 • φ‖ ^ 2)

/-- The `δ`-approximate Barnes–Wall norm `𝒩_δ(|φ⟩)` (`main.tex:503-510`), extended
scale-invariantly to all nonzero vectors via `‖ψ‖ ≤ δ ‖φ‖`. -/
noncomputable def approxBwNorm {n : ℕ} (δ : ℝ) (φ : Qubits n) : ENNReal :=
  ⨅ p : { p : ℂ × Qubits n //
      p.1 ≠ 0 ∧ ‖p.2‖ ≤ δ * ‖φ‖ ∧ p.1 • (φ + p.2) ∈ barnesWallLattice n },
    ENNReal.ofReal (‖p.1.1 • φ‖ ^ 2)

/-- Proportional minimality in `BW_n` (`main.tex:515-517`): `φ ∈ BW_n` and no strictly shorter
nonzero scalar multiple `c • φ` (`0 < ‖c‖ < 1`) lies in `BW_n`. -/
def IsPropMinimal {n : ℕ} (φ : Qubits n) : Prop :=
  φ ∈ barnesWallLattice n ∧ ∀ c : ℂ, 0 < ‖c‖ → ‖c‖ < 1 → c • φ ∉ barnesWallLattice n

theorem IsPropMinimal.mem_barnesWallLattice {n : ℕ} {φ : Qubits n} (h : IsPropMinimal φ) :
    φ ∈ barnesWallLattice n :=
  h.1

theorem IsPropMinimal.not_mem_of_norm_lt_one {n : ℕ} {φ : Qubits n} (h : IsPropMinimal φ)
    {c : ℂ} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) : c • φ ∉ barnesWallLattice n :=
  h.2 c hc0 hc1

theorem bwNorm_le_of_mem {n : ℕ} {φ : Qubits n} {c : ℂ} (hc : c ≠ 0)
    (hmem : c • φ ∈ barnesWallLattice n) :
    bwNorm φ ≤ ENNReal.ofReal (‖c • φ‖ ^ 2) :=
  iInf_le (fun x : { c : ℂ // c ≠ 0 ∧ c • φ ∈ barnesWallLattice n } ↦
    ENNReal.ofReal (‖x.1 • φ‖ ^ 2)) ⟨c, hc, hmem⟩

theorem bwNorm_le_of_mem_self {n : ℕ} {φ : Qubits n} (hmem : φ ∈ barnesWallLattice n) :
    bwNorm φ ≤ ENNReal.ofReal (‖φ‖ ^ 2) := by
  simpa using bwNorm_le_of_mem one_ne_zero (by simpa using hmem)

theorem bwNorm_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (φ : Qubits n) :
    bwNorm (c • φ) = bwNorm φ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨a, ha, hamem⟩ ↦ ?_
    have h1 := bwNorm_le_of_mem (φ := c • φ) (c := a * c⁻¹) (mul_ne_zero ha (inv_ne_zero hc))
      (by rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one])
    simpa [smul_smul, mul_assoc, inv_mul_cancel₀ hc] using h1
  · refine le_iInf fun ⟨a, ha, hamem⟩ ↦ ?_
    have h1 := bwNorm_le_of_mem (φ := φ) (c := a * c) (mul_ne_zero ha hc)
      (by rwa [mul_smul])
    simpa [mul_smul] using h1

theorem approxBwNorm_le_of_witness {n : ℕ} {δ : ℝ} {φ ψ : Qubits n} {c : ℂ}
    (hc : c ≠ 0) (hψ : ‖ψ‖ ≤ δ * ‖φ‖) (hmem : c • (φ + ψ) ∈ barnesWallLattice n) :
    approxBwNorm δ φ ≤ ENNReal.ofReal (‖c • φ‖ ^ 2) :=
  iInf_le (fun p : { p : ℂ × Qubits n //
      p.1 ≠ 0 ∧ ‖p.2‖ ≤ δ * ‖φ‖ ∧ p.1 • (φ + p.2) ∈ barnesWallLattice n } ↦
    ENNReal.ofReal (‖p.1.1 • φ‖ ^ 2)) ⟨(c, ψ), hc, hψ, hmem⟩

theorem approxBwNorm_smul {n : ℕ} (δ : ℝ) {a : ℂ} (ha : a ≠ 0) (φ : Qubits n) :
    approxBwNorm δ (a • φ) = approxBwNorm δ φ := by
  have hle (b : ℂ) (hb : b ≠ 0) (u : Qubits n) :
      approxBwNorm δ (b • u) ≤ approxBwNorm δ u := by
    refine le_iInf fun ⟨⟨c, ψ⟩, hc, hψ, hmem⟩ ↦ ?_
    have h1 := approxBwNorm_le_of_witness (δ := δ) (φ := b • u) (ψ := b • ψ) (c := c * b⁻¹)
      (mul_ne_zero hc (inv_ne_zero hb))
      (by rw [norm_smul, norm_smul, ← mul_assoc, mul_comm δ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hψ (norm_nonneg b))
      (by rwa [← smul_add, smul_smul, mul_assoc, inv_mul_cancel₀ hb, mul_one])
    simpa [smul_smul, mul_assoc, inv_mul_cancel₀ hb] using h1
  refine le_antisymm (hle a ha φ) ?_
  have h2 := hle a⁻¹ (inv_ne_zero ha) (a • φ)
  rwa [inv_smul_smul₀ ha] at h2

theorem exists_propMinimal_of_bwNorm_lt_top {n : ℕ} {φ : Qubits n} (hφ : φ ≠ 0)
    (hlt : bwNorm φ < ⊤) :
    ∃ c : ℂ, c ≠ 0 ∧ IsPropMinimal (c • φ) ∧ bwNorm φ = ENNReal.ofReal (‖c • φ‖ ^ 2) := by
  have hne : Nonempty { c : ℂ // c ≠ 0 ∧ c • φ ∈ barnesWallLattice n } := by
    by_contra h
    have : IsEmpty { c : ℂ // c ≠ 0 ∧ c • φ ∈ barnesWallLattice n } := not_nonempty_iff.mp h
    rw [bwNorm, iInf_of_empty] at hlt
    exact lt_irrefl ⊤ hlt
  rcases hne with ⟨⟨c₀, hc₀, hc₀_bw⟩⟩
  let S : Set (Qubits n) :=
    { v | v ∈ barnesWallLattice n ∧ ‖v‖ ≤ ‖c₀ • φ‖ ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • φ }
  have hS_fin : S.Finite :=
    (finite_barnesWallLattice_norm_le n ‖c₀ • φ‖).subset fun v hv ↦ ⟨hv.1, hv.2.1⟩
  have hS_ne : S.Nonempty := ⟨c₀ • φ, hc₀_bw, le_rfl, c₀, hc₀, rfl⟩
  obtain ⟨v, hvS, hv_min⟩ := Set.exists_min_image S (fun w ↦ ‖w‖ ^ 2) hS_fin hS_ne
  rcases hvS with ⟨hv_bw, hv_le, c, hc, rfl⟩
  have hmin_all : ∀ a : ℂ, a ≠ 0 → a • φ ∈ barnesWallLattice n → ‖c • φ‖ ^ 2 ≤ ‖a • φ‖ ^ 2 := by
    intro a ha habw
    by_cases hle : ‖a • φ‖ ≤ ‖c₀ • φ‖
    · exact hv_min (a • φ) ⟨habw, hle, a, ha, rfl⟩
    · push Not at hle
      have h1 : ‖c • φ‖ ≤ ‖c₀ • φ‖ := hv_le
      have h2 : ‖c • φ‖ ≤ ‖a • φ‖ := h1.trans hle.le
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  refine ⟨c, hc, ⟨hv_bw, ?_⟩, ?_⟩
  · intro a ha0 ha1 hamem
    rw [smul_smul] at hamem
    have ha_ne : a ≠ 0 := norm_pos_iff.mp ha0
    have hge := hmin_all (a * c) (mul_ne_zero ha_ne hc) hamem
    rw [mul_smul, norm_smul a (c • φ), mul_pow] at hge
    have hcf_pos : 0 < ‖c • φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero hc hφ))
    have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
    nlinarith [hge, hcf_pos, ha2]
  · refine le_antisymm (bwNorm_le_of_mem hc hv_bw) ?_
    refine le_iInf fun ⟨a, ha, habw⟩ ↦ ENNReal.ofReal_le_ofReal (hmin_all a ha habw)

theorem bwNorm_eq_of_isPropMinimal {n : ℕ} {φ : Qubits n} (_hφ : φ ≠ 0)
    (hmin : IsPropMinimal φ) : bwNorm φ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  refine le_antisymm (bwNorm_le_of_mem_self hmin.1) ?_
  refine le_iInf fun ⟨a, ha, habw⟩ ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have ha_ge : 1 ≤ ‖a‖ := by
    by_contra hlt
    push Not at hlt
    exact hmin.2 a (norm_pos_iff.mpr ha) hlt habw
  rw [norm_smul, mul_pow]
  have h1 : 1 ≤ ‖a‖ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖φ‖]

/-! ### Lemma `main.tex:519-521`: Counterexample and Sharp Repair -/

/-- Counterexample to the literal phrasing of Lemma `main.tex:519-521`: for `|φ⟩ = |0⟩` (which has
`𝒩(|0⟩) = 1 < ∞`), taking stabilizer states `|s₁⟩ = |0⟩` and `|s₂⟩ = H|0⟩ = |+⟩` yields
`⟨0|0⟩ / ⟨+|0⟩ = √2 ∉ ℚ(i)`. -/
theorem lem_bwNorm_fin_literal_counterexample :
    let e0 : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
    let φ : Qubits 1 := ketZero 1
    let s₁ : Qubits 1 := ketZero 1
    let s₂ : Qubits 1 := unitaryEquiv (place e0 gateH) (ketZero 1)
    bwNorm φ < ⊤ ∧ IsStabilizerState s₁ ∧ IsStabilizerState s₂ ∧
      inner ℂ s₂ φ ≠ 0 ∧ inner ℂ s₁ φ / inner ℂ s₂ φ ∉ gaussianField := by
  intro e0 φ s₁ s₂
  have hφ_bw : φ ∈ barnesWallLattice 1 := by
    simpa [φ, ketZero_eq_ket] using ket_mem_barnesWallLattice (fun _ : Fin 1 ↦ false)
  have hlt : bwNorm φ < ⊤ :=
    (bwNorm_le_of_mem_self hφ_bw).trans_lt ENNReal.ofReal_lt_top
  have hs₁ : IsStabilizerState s₁ := isStabilizerState_ketZero 1
  have hs₂ : IsStabilizerState s₂ :=
    (isStabilizerState_ketZero 1).clifford_apply (place_gateH_mem_cliffordGroup e0)
  have h1 : inner ℂ s₁ φ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ketZero]; simp
  have h2 : inner ℂ s₂ φ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    dsimp only [s₂, φ]
    rw [ketZero_eq_ket, inner_ket_right, unitaryEquiv_place_gateH]
    have h0 : Function.update (fun _ : Fin 1 ↦ false) (e0 0) false = fun _ ↦ false := by
      funext i; rw [Fin.eq_zero i]; simp [e0]
    have h1' : Function.update (fun _ : Fin 1 ↦ false) (e0 0) true = fun _ ↦ true := by
      funext i; rw [Fin.eq_zero i]; simp [e0]
    have hft : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
      have := congrFun h 0; simp at this
    rw [h0, h1', ket_apply, ket_apply, ite_eq_left rfl, ite_eq_right hft]
    simp [Complex.conj_ofReal]
  have h2_ne : inner ℂ s₂ φ ≠ 0 := by
    rw [h2]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hratio : inner ℂ s₁ φ / inner ℂ s₂ φ = (Real.sqrt 2 : ℂ) := by
    rw [h1, h2, one_div, ← Complex.ofReal_inv, inv_inv]
  refine ⟨hlt, hs₁, hs₂, h2_ne, ?_⟩
  rw [hratio, mem_gaussianField_iff]
  rintro ⟨a, b, hab⟩
  have hre := congrArg Complex.re hab
  simp only [Complex.ofReal_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ratCast_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
  exact irrational_sqrt_two ⟨a, hre.symm⟩

private theorem gaussianInt_div_mem_gaussianField (a b : GaussianInt) :
    (a : ℂ) / (b : ℂ) ∈ gaussianField := by
  have hmem (g : GaussianInt) : (g : ℂ) ∈ gaussianField := by
    rw [mem_gaussianField_iff]
    refine ⟨g.re, g.im, ?_⟩
    rw [GaussianInt.toComplex_def']; simp
  exact gaussianField.div_mem (hmem a) (hmem b)

/-- Sharp repair of Lemma `main.tex:519-521` (computational-basis form): `𝒩(|φ⟩) < ∞` iff all
ratios of computational-basis amplitudes lie in `ℚ(i)`. -/
theorem bwNorm_lt_top_iff_comp_ratios_mem_gaussianField {n : ℕ} {φ : Qubits n} (hφ : φ ≠ 0) :
    bwNorm φ < ⊤ ↔
      ∀ x y : Fin n → Bool, φ.ofLp y ≠ 0 → φ.ofLp x / φ.ofLp y ∈ gaussianField := by
  constructor
  · intro hlt x y hy
    obtain ⟨c, hc, hmin, -⟩ := exists_propMinimal_of_bwNorm_lt_top hφ hlt
    have hkx : ket x ∈ barnesWallLattice n := ket_mem_barnesWallLattice x
    have hky : ket y ∈ barnesWallLattice n := ket_mem_barnesWallLattice y
    obtain ⟨gx, hgx⟩ := one_sub_I_pow_mul_inner_mem_gaussianInt hkx hmin.1
    obtain ⟨gy, hgy⟩ := one_sub_I_pow_mul_inner_mem_gaussianInt hky hmin.1
    rw [inner_smul_right, inner_ket_left] at hgx hgy
    have hfac_ne : (1 - Complex.I) ^ n * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero n one_sub_I_ne_zero) hc
    have hratio : φ.ofLp x / φ.ofLp y = (gx : ℂ) / (gy : ℂ) := by
      rw [← hgx, ← hgy]
      have h1 : (1 - Complex.I) ^ n * (c * φ.ofLp x) = ((1 - Complex.I) ^ n * c) * φ.ofLp x := by
        ring
      have h2 : (1 - Complex.I) ^ n * (c * φ.ofLp y) = ((1 - Complex.I) ^ n * c) * φ.ofLp y := by
        ring
      rw [h1, h2, mul_div_mul_left _ _ hfac_ne]
    rw [hratio]
    exact gaussianInt_div_mem_gaussianField gx gy
  · intro hrat
    have hex : ∃ y : Fin n → Bool, φ.ofLp y ≠ 0 := by
      by_contra h; push Not at h; exact hφ (by ext y; exact h y)
    rcases hex with ⟨y₀, hy₀⟩
    have hq : ∀ x : Fin n → Bool, ∃ a b : ℚ, φ.ofLp x / φ.ofLp y₀ = (a : ℂ) + (b : ℂ) * Complex.I :=
      fun x ↦ (mem_gaussianField_iff _).mp (hrat x y₀ hy₀)
    choose a b hab using hq
    let D : ℕ := ∏ x : Fin n → Bool, ((a x).den * (b x).den)
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ mul_pos (a x).pos (b x).pos
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let c : ℂ := (D : ℂ) / φ.ofLp y₀
    have hc_ne : c ≠ 0 := div_ne_zero hD_ne hy₀
    have hc_mem : c • φ ∈ barnesWallLattice n := by
      have hexpand : c • φ = ∑ x : Fin n → Bool, (c * φ.ofLp x) • ket x := by
        rw [← sum_smul_ket (c • φ)]
        refine Finset.sum_congr rfl fun x _ ↦ by simp
      rw [hexpand]
      refine (barnesWallLattice n).sum_mem fun x _ ↦ ?_
      have hdvd_a : (a x).den ∣ D :=
        dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))
      have hdvd_b : (b x).den ∣ D :=
        dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))
      rcases hdvd_a with ⟨ka, hka⟩
      rcases hdvd_b with ⟨kb, hkb⟩
      let g : GaussianInt := ⟨(a x).num * (ka : ℤ), (b x).num * (kb : ℤ)⟩
      have hg_eq : (g : ℂ) = c * φ.ofLp x := by
        have hmul : c * φ.ofLp x = (D : ℂ) * (φ.ofLp x / φ.ofLp y₀) := by
          dsimp only [c]; field_simp [hy₀]
        rw [hmul, hab x, GaussianInt.toComplex_def']
        have hqa : (D : ℂ) * (a x : ℂ) = (((a x).num * (ka : ℤ) : ℤ) : ℂ) := by
          rw [Rat.cast_def, hka]
          push_cast
          have hden : ((a x).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (a x).den_nz
          field_simp [hden]
        have hqb : (D : ℂ) * (b x : ℂ) = (((b x).num * (kb : ℤ) : ℤ) : ℂ) := by
          rw [Rat.cast_def, hkb]
          push_cast
          have hden : ((b x).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (b x).den_nz
          field_simp [hden]
        simp only [mul_add, ← mul_assoc, hqa, hqb]
      rw [← hg_eq]
      exact gaussianInt_smul_mem_barnesWallLattice g (ket_mem_barnesWallLattice x)
    exact (bwNorm_le_of_mem hc_ne hc_mem).trans_lt ENNReal.ofReal_lt_top

/-- Sharp repair of Lemma `main.tex:519-521` (stabilizer-state form): `𝒩(|φ⟩) < ∞` iff for all
stabilizer-state representatives `s₁, s₂ ∈ BW_n` with `‖s₁‖ = ‖s₂‖ = 1` and `⟨s₂|φ⟩ ≠ 0`,
`⟨s₁|φ⟩ / ⟨s₂|φ⟩ ∈ ℚ(i)`. -/
theorem bwNorm_lt_top_iff_ratios_mem_gaussianField {n : ℕ} {φ : Qubits n} (hφ : φ ≠ 0) :
    bwNorm φ < ⊤ ↔
      ∀ s₁ s₂ : Qubits n, s₁ ∈ barnesWallLattice n → ‖s₁‖ = 1 →
        s₂ ∈ barnesWallLattice n → ‖s₂‖ = 1 →
        inner ℂ s₂ φ ≠ 0 → inner ℂ s₁ φ / inner ℂ s₂ φ ∈ gaussianField := by
  constructor
  · intro hlt s₁ s₂ hs₁ _ hs₂ _ hne
    obtain ⟨c, hc, hmin, -⟩ := exists_propMinimal_of_bwNorm_lt_top hφ hlt
    obtain ⟨g₁, hg₁⟩ := one_sub_I_pow_mul_inner_mem_gaussianInt hs₁ hmin.1
    obtain ⟨g₂, hg₂⟩ := one_sub_I_pow_mul_inner_mem_gaussianInt hs₂ hmin.1
    rw [inner_smul_right] at hg₁ hg₂
    have hfac_ne : (1 - Complex.I) ^ n * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero n one_sub_I_ne_zero) hc
    have hratio : inner ℂ s₁ φ / inner ℂ s₂ φ = (g₁ : ℂ) / (g₂ : ℂ) := by
      rw [← hg₁, ← hg₂]
      have h1 : (1 - Complex.I) ^ n * (c * inner ℂ s₁ φ) =
          ((1 - Complex.I) ^ n * c) * inner ℂ s₁ φ := by ring
      have h2 : (1 - Complex.I) ^ n * (c * inner ℂ s₂ φ) =
          ((1 - Complex.I) ^ n * c) * inner ℂ s₂ φ := by ring
      rw [h1, h2, mul_div_mul_left _ _ hfac_ne]
    rw [hratio]
    exact gaussianInt_div_mem_gaussianField g₁ g₂
  · intro hrat
    rw [bwNorm_lt_top_iff_comp_ratios_mem_gaussianField hφ]
    intro x y hy
    simpa [inner_ket_left] using
      hrat (ket x) (ket y) (ket_mem_barnesWallLattice x) (norm_ket x)
        (ket_mem_barnesWallLattice y) (norm_ket y) (by simpa [inner_ket_left] using hy)

/-! ### Lemma `lem_gcd_prop_min` (`main.tex:531-533`) -/

/-- The `GaussianInt` coordinate `(1 - i)^n ⟨x̃ | φ⟩` for `φ ∈ BW_n` (`main.tex:532`). -/
noncomputable def bwDualCoord {n : ℕ} (φ : Qubits n) (hφ : φ ∈ barnesWallLattice n)
    (x : Fin n → Bool) : GaussianInt :=
  ((mem_barnesWallLattice_iff_ketTilde_inner φ).mp hφ x).choose

theorem bwDualCoord_spec {n : ℕ} {φ : Qubits n} (hφ : φ ∈ barnesWallLattice n)
    (x : Fin n → Bool) :
    (bwDualCoord φ hφ x : ℂ) = (1 - Complex.I) ^ n * inner ℂ (ketTilde n x) φ :=
  ((mem_barnesWallLattice_iff_ketTilde_inner φ).mp hφ x).choose_spec.symm

theorem gaussianInt_toComplex_injective : Function.Injective GaussianInt.toComplex := by
  intro a b hab
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  rw [GaussianInt.toComplex_def', GaussianInt.toComplex_def'] at hre him
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  ext
  · exact_mod_cast hre
  · exact_mod_cast him

private theorem exists_bwDualCoord_ne_zero {n : ℕ} {φ : Qubits n} (hφ : φ ∈ barnesWallLattice n)
    (hφ0 : φ ≠ 0) : ∃ x : Fin n → Bool, bwDualCoord φ hφ x ≠ 0 := by
  by_contra h
  push Not at h
  apply hφ0
  have hinner0 : ∀ x : Fin n → Bool, inner ℂ (ketTilde n x) φ = 0 := by
    intro x
    have hspec := bwDualCoord_spec hφ x
    rw [h x, GaussianInt.toComplex_zero] at hspec
    exact (mul_eq_zero.mp hspec.symm).resolve_left (pow_ne_zero n one_sub_I_ne_zero)
  have hspan : Submodule.span ℂ (Set.range (ketTilde n)) = ⊤ := by
    have hli := ketTilde_linearIndependent n
    have hcard : Module.finrank ℂ (Qubits n) = Fintype.card (Fin n → Bool) := by
      rw [finrank_euclideanSpace]
    exact hli.span_eq_top_of_card_eq_finrank hcard.symm
  have hself : inner ℂ φ φ = 0 := by
    have hmem : φ ∈ Submodule.span ℂ (Set.range (ketTilde n)) := by rw [hspan]; trivial
    refine Submodule.span_induction (p := fun y _ ↦ inner ℂ y φ = 0)
      (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
    rcases hy with ⟨x, rfl⟩
    exact hinner0 x
  exact inner_self_eq_zero.mp hself

private theorem gaussianInt_coprime_reduce (a b : GaussianInt) (hb : b ≠ 0) :
    ∃ p q : GaussianInt, q ≠ 0 ∧ (a : ℂ) / (b : ℂ) = (p : ℂ) / (q : ℂ) ∧
      ∃ u v : GaussianInt, u * p + v * q = 1 := by
  let d : GaussianInt := EuclideanDomain.gcd a b
  have hd_ne : d ≠ 0 := fun h ↦ hb (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  rcases EuclideanDomain.gcd_dvd_left a b with ⟨p, hp⟩
  rcases EuclideanDomain.gcd_dvd_right a b with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h ↦ hb (by rw [hq, h, mul_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  let u : GaussianInt := EuclideanDomain.gcdA a b
  let v : GaussianInt := EuclideanDomain.gcdB a b
  have hcop : u * p + v * q = 1 := by
    have h1 : d * (u * p + v * q) = d * 1 := by
      calc d * (u * p + v * q) = (d * p) * u + (d * q) * v := by ring
        _ = a * u + b * v := by rw [← hp, ← hq]
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd_ne h1
  refine ⟨p, q, hq_ne, ?_, u, v, hcop⟩
  have hd_c : (d : ℂ) ≠ 0 := fun h ↦ hd_ne (gaussianInt_toComplex_injective (by simpa using h))
  have ha_eq : (a : ℂ) = (d : ℂ) * (p : ℂ) := by
    rw [hp, GaussianInt.toComplex_mul]
  have hb_eq : (b : ℂ) = (d : ℂ) * (q : ℂ) := by
    rw [hq, GaussianInt.toComplex_mul]
  rw [ha_eq, hb_eq, mul_div_mul_left _ _ hd_c]

theorem gaussianInt_norm_sq_eq (g : GaussianInt) :
    ‖(g : ℂ)‖ ^ 2 = (g.norm : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, GaussianInt.toComplex_def', Zsqrtd.norm]
  simp

theorem gaussianInt_ge_one_of_ne_zero {g : GaussianInt} (hg : g ≠ 0) :
    1 ≤ ‖(g : ℂ)‖ := by
  have hnorm_pos : (0 : ℤ) < g.norm := by
    rw [Zsqrtd.norm]
    have hne : g.re ≠ 0 ∨ g.im ≠ 0 := by
      by_contra h; push Not at h
      exact hg (Zsqrtd.ext h.1 h.2)
    rcases hne with h | h
    · have h1 : 0 < g.re * g.re := mul_self_pos.mpr h
      have h2 : 0 ≤ g.im * g.im := mul_self_nonneg g.im
      linarith
    · have h1 : 0 ≤ g.re * g.re := mul_self_nonneg g.re
      have h2 : 0 < g.im * g.im := mul_self_pos.mpr h
      linarith
  have h1 : (1 : ℝ) ≤ (g.norm : ℝ) := by exact_mod_cast hnorm_pos
  have hsq := gaussianInt_norm_sq_eq g
  nlinarith [norm_nonneg (g : ℂ)]

/-- Lemma `lem_gcd_prop_min` (`main.tex:531-533`): a nonzero vector `φ ∈ BW_n` is proportionally
minimal iff the `ℤ[i]`-gcd of `{(1 - i)^n ⟨x̃ | φ⟩}_{x ∈ {0,1}^n}` is a unit (`1` up to units). -/
theorem lem_gcd_prop_min {n : ℕ} {φ : Qubits n} (hφ : φ ∈ barnesWallLattice n) (hφ0 : φ ≠ 0) :
    IsPropMinimal φ ↔
      ∀ d : GaussianInt, (∀ x : Fin n → Bool, d ∣ bwDualCoord φ hφ x) → IsUnit d := by
  constructor
  · intro hmin d hd
    by_contra hnot
    obtain ⟨x₀, hx₀⟩ := exists_bwDualCoord_ne_zero hφ hφ0
    have hd_ne : d ≠ 0 := fun h0 ↦ hx₀ (by
      rcases hd x₀ with ⟨q, hq⟩; rw [h0, zero_mul] at hq; exact hq)
    have hd_gt1 : 1 < ‖(d : ℂ)‖ := by
      have hge := gaussianInt_ge_one_of_ne_zero hd_ne
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        apply hnot
        rw [isUnit_gaussianInt_iff_norm_eq_one]
        have hsq := gaussianInt_norm_sq_eq d
        rw [← heq, one_pow] at hsq
        exact_mod_cast hsq.symm
      · exact hlt
    have hd_c_ne : (d : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv_mem : (d : ℂ)⁻¹ • φ ∈ barnesWallLattice n := by
      rw [mem_barnesWallLattice_iff_ketTilde_inner]
      intro x
      rcases hd x with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hspec := bwDualCoord_spec hφ x
      rw [hq, GaussianInt.toComplex_mul] at hspec
      rw [inner_smul_right]
      calc (1 - Complex.I) ^ n * ((d : ℂ)⁻¹ * inner ℂ (ketTilde n x) φ)
          = (d : ℂ)⁻¹ * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n x) φ) := by ring
        _ = (d : ℂ)⁻¹ * ((d : ℂ) * (q : ℂ)) := by rw [← hspec]
        _ = (q : ℂ) := inv_mul_cancel_left₀ hd_c_ne _
    exact hmin.2 (d : ℂ)⁻¹ (by rw [norm_inv]; positivity)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hd_gt1) hinv_mem
  · intro hgcd
    refine ⟨hφ, fun c hc0 hc1 hcmem ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := exists_bwDualCoord_ne_zero hφ hφ0
    let a : GaussianInt := bwDualCoord (c • φ) hcmem x₀
    let b : GaussianInt := bwDualCoord φ hφ x₀
    have hc_eq : c = (a : ℂ) / (b : ℂ) := by
      have ha := bwDualCoord_spec hcmem x₀
      have hb := bwDualCoord_spec hφ x₀
      rw [inner_smul_right] at ha
      have hbc : (b : ℂ) ≠ 0 :=
        fun h0 ↦ hx₀ (gaussianInt_toComplex_injective (by simpa [b] using h0))
      rw [eq_div_iff hbc]
      calc c * (b : ℂ) = c * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n x₀) φ) := by rw [hb]
        _ = (1 - Complex.I) ^ n * (c * inner ℂ (ketTilde n x₀) φ) := by ring
        _ = (a : ℂ) := ha.symm
    obtain ⟨p, q, hq_ne, hdiv, u, v, hcop⟩ := gaussianInt_coprime_reduce a b hx₀
    have hq_c_ne : (q : ℂ) ≠ 0 :=
      fun h0 ↦ hq_ne (gaussianInt_toComplex_injective (by simpa using h0))
    have hc_pq : c = (p : ℂ) / (q : ℂ) := hc_eq.trans hdiv
    have hinv_q_mem : (q : ℂ)⁻¹ • φ ∈ barnesWallLattice n := by
      have hcomb : (u : ℂ) • (c • φ) + (v : ℂ) • φ ∈ barnesWallLattice n :=
        (barnesWallLattice n).add_mem (gaussianInt_smul_mem_barnesWallLattice u hcmem)
          (gaussianInt_smul_mem_barnesWallLattice v hφ)
      have hcomb_eq : (u : ℂ) • (c • φ) + (v : ℂ) • φ = (q : ℂ)⁻¹ • φ := by
        rw [smul_smul, ← add_smul]
        congr 1
        have h1 : (u : ℂ) * (p : ℂ) + (v : ℂ) * (q : ℂ) = 1 := by
          have := congrArg GaussianInt.toComplex hcop
          simpa [GaussianInt.toComplex_add, GaussianInt.toComplex_mul] using this
        rw [hc_pq]
        field_simp [hq_c_ne]
        linear_combination h1
      rwa [hcomb_eq] at hcomb
    have hqdvd : ∀ x : Fin n → Bool, q ∣ bwDualCoord φ hφ x := by
      intro x
      refine ⟨bwDualCoord ((q : ℂ)⁻¹ • φ) hinv_q_mem x, ?_⟩
      apply gaussianInt_toComplex_injective
      rw [GaussianInt.toComplex_mul, bwDualCoord_spec hφ x, bwDualCoord_spec hinv_q_mem x,
        inner_smul_right]
      field_simp [hq_c_ne]
    have hqunit : IsUnit q := hgcd q hqdvd
    have hq_norm1 : ‖(q : ℂ)‖ = 1 := by
      have hsq := gaussianInt_norm_sq_eq q
      rw [(isUnit_gaussianInt_iff_norm_eq_one q).mp hqunit, Int.cast_one] at hsq
      nlinarith [norm_nonneg (q : ℂ)]
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hc_pq, hp0, GaussianInt.toComplex_zero, zero_div, norm_zero] at hc0
      exact lt_irrefl 0 hc0
    have hp_ge1 : 1 ≤ ‖(p : ℂ)‖ := gaussianInt_ge_one_of_ne_zero hp_ne
    rw [hc_pq, norm_div, hq_norm1, div_one] at hc1
    linarith

/-- If `φ` is proportionally minimal in `BW_n` and `c • φ ∈ BW_n`, then `c ∈ ℤ[i]`. -/
theorem scalar_mem_gaussianInt_of_isPropMinimal {n : ℕ} {φ : Qubits n} (hφ0 : φ ≠ 0)
    (hmin : IsPropMinimal φ) {c : ℂ} (hc : c • φ ∈ barnesWallLattice n) :
    ∃ g : GaussianInt, (g : ℂ) = c := by
  by_cases hc0 : c = 0
  · exact ⟨0, by simp [hc0]⟩
  · obtain ⟨x₀, hx₀⟩ := exists_bwDualCoord_ne_zero hmin.1 hφ0
    let a : GaussianInt := bwDualCoord (c • φ) hc x₀
    let b : GaussianInt := bwDualCoord φ hmin.1 x₀
    have hc_eq : c = (a : ℂ) / (b : ℂ) := by
      have ha := bwDualCoord_spec hc x₀
      have hb := bwDualCoord_spec hmin.1 x₀
      rw [inner_smul_right] at ha
      have hbc : (b : ℂ) ≠ 0 :=
        fun h0 ↦ hx₀ (gaussianInt_toComplex_injective (by simpa [b] using h0))
      rw [eq_div_iff hbc]
      calc c * (b : ℂ) = c * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n x₀) φ) := by rw [hb]
        _ = (1 - Complex.I) ^ n * (c * inner ℂ (ketTilde n x₀) φ) := by ring
        _ = (a : ℂ) := ha.symm
    obtain ⟨p, q, hq_ne, hdiv, u, v, hcop⟩ := gaussianInt_coprime_reduce a b hx₀
    have hq_c_ne : (q : ℂ) ≠ 0 :=
      fun h0 ↦ hq_ne (gaussianInt_toComplex_injective (by simpa using h0))
    have hc_pq : c = (p : ℂ) / (q : ℂ) := hc_eq.trans hdiv
    have hinv_q_mem : (q : ℂ)⁻¹ • φ ∈ barnesWallLattice n := by
      have hcomb : (u : ℂ) • (c • φ) + (v : ℂ) • φ ∈ barnesWallLattice n :=
        (barnesWallLattice n).add_mem (gaussianInt_smul_mem_barnesWallLattice u hc)
          (gaussianInt_smul_mem_barnesWallLattice v hmin.1)
      have hcomb_eq : (u : ℂ) • (c • φ) + (v : ℂ) • φ = (q : ℂ)⁻¹ • φ := by
        rw [smul_smul, ← add_smul]; congr 1
        have h1 : (u : ℂ) * (p : ℂ) + (v : ℂ) * (q : ℂ) = 1 := by
          have := congrArg GaussianInt.toComplex hcop
          simpa [GaussianInt.toComplex_add, GaussianInt.toComplex_mul] using this
        rw [hc_pq]; field_simp [hq_c_ne]; linear_combination h1
      rwa [hcomb_eq] at hcomb
    have hqdvd : ∀ x : Fin n → Bool, q ∣ bwDualCoord φ hmin.1 x := by
      intro x
      refine ⟨bwDualCoord ((q : ℂ)⁻¹ • φ) hinv_q_mem x, ?_⟩
      apply gaussianInt_toComplex_injective
      rw [GaussianInt.toComplex_mul, bwDualCoord_spec hmin.1 x, bwDualCoord_spec hinv_q_mem x,
        inner_smul_right]
      field_simp [hq_c_ne]
    rcases (lem_gcd_prop_min hmin.1 hφ0).mp hmin q hqdvd with ⟨qu, hqu⟩
    refine ⟨p * (qu⁻¹ : GaussianIntˣ), ?_⟩
    rw [GaussianInt.toComplex_mul, hc_pq, eq_div_iff hq_c_ne, ← hqu, mul_assoc]
    have h1 : ((qu⁻¹ : GaussianIntˣ) : GaussianInt) * (qu : GaussianInt) = 1 := by
      exact_mod_cast Units.inv_mul qu
    rw [← GaussianInt.toComplex_mul, h1, GaussianInt.toComplex_one, mul_one]

/-! ### Theorem `thm_magic_props` / `propertiesofN` (`main.tex:210-222, 548-595`) -/

/-- Theorem `thm_magic_props` (i): Clifford invariance of `𝒩` (`main.tex:212, 551`). -/
theorem bwNorm_clifford {n : ℕ} {C : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hC : C ∈ cliffordGroup n) (φ : Qubits n) :
    bwNorm (unitaryEquiv C φ) = bwNorm φ := by
  rcases (cliffordGroup_eq_bwCliffordGroup_upToPhase n).1 C hC with ⟨D, ω, hD, hω, hCD⟩
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
  have hCeq : unitaryEquiv C φ = ω • unitaryEquiv D φ := by
    ext x
    rw [unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply, hCD,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hCeq, bwNorm_smul hω_ne]
  have hle (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U ∈ bwCliffordGroup n) (u : Qubits n) :
      bwNorm (unitaryEquiv U u) ≤ bwNorm u := by
    refine le_iInf fun ⟨c, hc, hcmem⟩ ↦ ?_
    have hmem : c • unitaryEquiv U u ∈ barnesWallLattice n := by
      rw [← map_smul]; exact bwCliffordGroup_mapsTo_barnesWallLattice hU hcmem
    have h1 := bwNorm_le_of_mem hc hmem
    rwa [← map_smul, LinearIsometryEquiv.norm_map] at h1
  refine le_antisymm (hle D hD φ) ?_
  have h2 := hle D⁻¹ ((bwCliffordGroup n).inv_mem hD) (unitaryEquiv D φ)
  rwa [← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one] at h2

/-- Theorem `thm_magic_props` (i): Clifford invariance of `𝒩_δ` (`main.tex:212, 551`). -/
theorem approxBwNorm_clifford {n : ℕ} (δ : ℝ) {C : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hC : C ∈ cliffordGroup n) (φ : Qubits n) :
    approxBwNorm δ (unitaryEquiv C φ) = approxBwNorm δ φ := by
  rcases (cliffordGroup_eq_bwCliffordGroup_upToPhase n).1 C hC with ⟨D, ω, hD, hω, hCD⟩
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
  have hCeq : unitaryEquiv C φ = ω • unitaryEquiv D φ := by
    ext x
    rw [unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply, hCD,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hCeq, approxBwNorm_smul δ hω_ne]
  have hle (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U ∈ bwCliffordGroup n) (u : Qubits n) :
      approxBwNorm δ (unitaryEquiv U u) ≤ approxBwNorm δ u := by
    refine le_iInf fun ⟨⟨c, ψ⟩, hc, hψ, hmem⟩ ↦ ?_
    have h1 := approxBwNorm_le_of_witness (δ := δ) (φ := unitaryEquiv U u)
      (ψ := unitaryEquiv U ψ) (c := c) hc
      (by simpa [LinearIsometryEquiv.norm_map] using hψ)
      (by rw [← map_add, ← map_smul]; exact bwCliffordGroup_mapsTo_barnesWallLattice hU hmem)
    rwa [← map_smul, LinearIsometryEquiv.norm_map] at h1
  refine le_antisymm (hle D hD φ) ?_
  have h2 := hle D⁻¹ ((bwCliffordGroup n).inv_mem hD) (unitaryEquiv D φ)
  rwa [← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one] at h2

/-- Theorem `thm_magic_props` (ii): `𝒩(|φ⟩) ≥ 1` for every nonzero vector `φ`, with equality iff
`φ` is proportional to a stabilizer state (`main.tex:213, 552`). -/
theorem one_le_bwNorm {n : ℕ} {φ : Qubits n} (hφ : φ ≠ 0) :
    1 ≤ bwNorm φ := by
  refine le_iInf fun ⟨c, hc, hmem⟩ ↦ ?_
  have hge := norm_ge_one_of_mem_barnesWallLattice hmem (smul_ne_zero hc hφ)
  have hsq : (1 : ℝ) ≤ ‖c • φ‖ ^ 2 := by nlinarith
  simpa using ENNReal.ofReal_le_ofReal hsq

theorem bwNorm_eq_one_iff {n : ℕ} {φ : Qubits n} (hφ : φ ≠ 0) :
    bwNorm φ = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ IsStabilizerState (c • φ) := by
  constructor
  · intro heq
    have hlt : bwNorm φ < ⊤ := by rw [heq]; exact ENNReal.one_lt_top
    obtain ⟨c, hc, hmin, hbw⟩ := exists_propMinimal_of_bwNorm_lt_top hφ hlt
    rw [heq] at hbw
    have hsq : ‖c • φ‖ ^ 2 = 1 := by
      have h1 : ENNReal.ofReal 1 = ENNReal.ofReal (‖c • φ‖ ^ 2) := by simpa using hbw
      exact ((ENNReal.ofReal_eq_ofReal_iff zero_le_one (sq_nonneg _)).mp h1).symm
    have hnorm : ‖c • φ‖ = 1 := by nlinarith [norm_nonneg (c • φ)]
    have hst := (norm_eq_one_iff_isStabilizerStateUpToPhase hmin.1).mp hnorm
    rcases (isStabilizerStateUpToPhase_iff _).mp hst with ⟨ω, hω, hst'⟩
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
    exact ⟨ω * c, mul_ne_zero hω_ne hc, by rwa [mul_smul]⟩
  · rintro ⟨c, hc, hst⟩
    rcases isStabilizerState_mem_barnesWallLattice_upToPhase hst with ⟨ω, hω, hmem⟩
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
    have hle : bwNorm φ ≤ 1 := by
      have h1 := bwNorm_le_of_mem (φ := φ) (c := ω * c) (mul_ne_zero hω_ne hc) (by rwa [mul_smul])
      rw [mul_smul, norm_smul, hω, hst.norm_eq_one, mul_one, one_pow, ENNReal.ofReal_one] at h1
      exact h1
    exact le_antisymm hle (one_le_bwNorm hφ)

theorem bwNorm_eq_one_iff_isStabilizerStateUpToPhase {n : ℕ} {φ : Qubits n} (hφ : ‖φ‖ = 1) :
    bwNorm φ = 1 ↔ IsStabilizerStateUpToPhase φ := by
  have hφ0 : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ]; norm_num)
  rw [bwNorm_eq_one_iff hφ0, isStabilizerStateUpToPhase_iff]
  constructor
  · rintro ⟨c, -, hst⟩
    have hc1 : ‖c‖ = 1 := by
      have h := hst.norm_eq_one
      rw [norm_smul, hφ, mul_one] at h
      exact h
    exact ⟨c, hc1, hst⟩
  · rintro ⟨ω, hω, hst⟩
    exact ⟨ω, norm_ne_zero_iff.mp (by rw [hω]; norm_num), hst⟩

private theorem gaussianInt_exists_irreducible_dvd {d : GaussianInt} (hd0 : d ≠ 0)
    (hd : ¬ IsUnit d) : ∃ p : GaussianInt, Irreducible p ∧ p ∣ d := by
  induction hn : d.norm.natAbs using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    by_cases hirr : Irreducible d
    · exact ⟨d, hirr, dvd_rfl⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, rfl, ha, hb⟩ := hirr hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hd0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hd0
      have ha_gt1 : 1 < a.norm.natAbs := by
        have ha_pos : 0 < a.norm := by
          have := gaussianInt_ge_one_of_ne_zero ha0
          have hsq := gaussianInt_norm_sq_eq a
          have : (1 : ℝ) ≤ (a.norm : ℝ) := by nlinarith
          exact_mod_cast (by linarith : (0 : ℝ) < (a.norm : ℝ))
        have hne1 : a.norm ≠ 1 := fun h ↦ ha ((isUnit_gaussianInt_iff_norm_eq_one a).mpr h)
        omega
      have hb_gt1 : 1 < b.norm.natAbs := by
        have hb_pos : 0 < b.norm := by
          have := gaussianInt_ge_one_of_ne_zero hb0
          have hsq := gaussianInt_norm_sq_eq b
          have : (1 : ℝ) ≤ (b.norm : ℝ) := by nlinarith
          exact_mod_cast (by linarith : (0 : ℝ) < (b.norm : ℝ))
        have hne1 : b.norm ≠ 1 := fun h ↦ hb ((isUnit_gaussianInt_iff_norm_eq_one b).mpr h)
        omega
      have hmul : (a * b).norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
        rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have ha_lt : a.norm.natAbs < k := by
        rw [← hn, hmul]; exact lt_mul_of_one_lt_right (by omega) hb_gt1
      obtain ⟨p, hp, hpa⟩ := ih a.norm.natAbs ha_lt ha0 ha rfl
      exact ⟨p, hp, dvd_mul_of_dvd_left hpa b⟩

/-- Theorem `thm_magic_props` (iii): multiplicativity of `𝒩` on tensor products of states with
finite Barnes–Wall norm (`main.tex:214-216, 553-555, 565-578`). -/
theorem bwNorm_tensorState {n m : ℕ} {φ : Qubits n} {ψ : Qubits m}
    (hφ0 : φ ≠ 0) (hψ0 : ψ ≠ 0) (hφ : bwNorm φ < ⊤) (hψ : bwNorm ψ < ⊤) :
    bwNorm (tensorState φ ψ) = bwNorm φ * bwNorm ψ := by
  obtain ⟨c₁, hc₁, hmin₁, hbw₁⟩ := exists_propMinimal_of_bwNorm_lt_top hφ0 hφ
  obtain ⟨c₂, hc₂, hmin₂, hbw₂⟩ := exists_propMinimal_of_bwNorm_lt_top hψ0 hψ
  let u : Qubits n := c₁ • φ
  let v : Qubits m := c₂ • ψ
  have hu0 : u ≠ 0 := smul_ne_zero hc₁ hφ0
  have hv0 : v ≠ 0 := smul_ne_zero hc₂ hψ0
  have huv_eq : tensorState u v = (c₁ * c₂) • tensorState φ ψ := by
    ext x; simp [u, v, tensorState_apply]; ring
  have huv0 : tensorState u v ≠ 0 := by
    have hnorm : ‖tensorState u v‖ = ‖u‖ * ‖v‖ := norm_tensorState u v
    exact norm_ne_zero_iff.mp (by
      rw [hnorm]
      exact mul_ne_zero (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hv0))
  have huv_bw : tensorState u v ∈ barnesWallLattice (n + m) :=
    tensorState_mem_barnesWallLattice hmin₁.1 hmin₂.1
  have hcoord (x : Fin (n + m) → Bool) :
      bwDualCoord (tensorState u v) huv_bw x =
        bwDualCoord u hmin₁.1 (fun i ↦ x (Fin.castAdd m i)) *
          bwDualCoord v hmin₂.1 (fun j ↦ x (Fin.natAdd n j)) := by
    apply gaussianInt_toComplex_injective
    rw [GaussianInt.toComplex_mul, bwDualCoord_spec huv_bw x, bwDualCoord_spec hmin₁.1,
      bwDualCoord_spec hmin₂.1]
    have hkt : ketTilde (n + m) x =
        tensorState (ketTilde n (fun i ↦ x (Fin.castAdd m i)))
          (ketTilde m (fun j ↦ x (Fin.natAdd n j))) := by
      ext y
      simp only [ketTilde_apply, tensorState_apply, Fin.prod_univ_add]
    rw [hkt, inner_tensorState, pow_add]
    ring
  have huv_min : IsPropMinimal (tensorState u v) := by
    rw [lem_gcd_prop_min huv_bw huv0]
    intro d hd
    by_contra hnot
    obtain ⟨x₀, hx₀⟩ := exists_bwDualCoord_ne_zero huv_bw huv0
    have hd0 : d ≠ 0 := fun h0 ↦ hx₀ (by
      rcases hd x₀ with ⟨q, hq⟩; rw [h0, zero_mul] at hq; exact hq)
    obtain ⟨p, hp_irr, hpd⟩ := gaussianInt_exists_irreducible_dvd hd0 hnot
    have hp_all : ∀ x, p ∣ bwDualCoord (tensorState u v) huv_bw x :=
      fun x ↦ dvd_trans hpd (hd x)
    have hnot₁ : ∃ x₁ : Fin n → Bool, ¬ p ∣ bwDualCoord u hmin₁.1 x₁ := by
      by_contra hall; push Not at hall
      exact hp_irr.not_isUnit ((lem_gcd_prop_min hmin₁.1 hu0).mp hmin₁ p hall)
    have hnot₂ : ∃ x₂ : Fin m → Bool, ¬ p ∣ bwDualCoord v hmin₂.1 x₂ := by
      by_contra hall; push Not at hall
      exact hp_irr.not_isUnit ((lem_gcd_prop_min hmin₂.1 hv0).mp hmin₂ p hall)
    rcases hnot₁ with ⟨x₁, hx₁⟩
    rcases hnot₂ with ⟨x₂, hx₂⟩
    have hdiv := hp_all (Fin.append x₁ x₂)
    rw [hcoord] at hdiv
    have hca : (fun i : Fin n ↦ Fin.append x₁ x₂ (Fin.castAdd m i)) = x₁ :=
      funext fun i ↦ Fin.append_left x₁ x₂ i
    have hna : (fun j : Fin m ↦ Fin.append x₁ x₂ (Fin.natAdd n j)) = x₂ :=
      funext fun j ↦ Fin.append_right x₁ x₂ j
    rw [hca, hna] at hdiv
    rcases gaussianInt_irreducible_dvd_mul hp_irr hdiv with h1 | h2
    · exact hx₁ h1
    · exact hx₂ h2
  have hbw_uv : bwNorm (tensorState u v) = ENNReal.ofReal (‖tensorState u v‖ ^ 2) :=
    bwNorm_eq_of_isPropMinimal huv0 huv_min
  rw [huv_eq, bwNorm_smul (mul_ne_zero hc₁ hc₂)] at hbw_uv
  rw [hbw_uv, ← huv_eq, hbw₁, hbw₂, norm_tensorState, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

/-- Reindexing qubits by a bijection `e : Fin n ≃ Fin m` preserves Barnes–Wall membership and
`bwNorm`. -/
theorem reindex_mem_barnesWallLattice_iff {n m : ℕ} (e : Fin n ≃ Fin m) (φ : Qubits n) :
    (WithLp.toLp 2 fun x : Fin m → Bool ↦ φ.ofLp (x ∘ e)) ∈ barnesWallLattice m ↔
      φ ∈ barnesWallLattice n := by
  have hnm : n = m := by
    have := Fintype.card_congr e
    simpa using this
  subst hnm
  let eB : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x ↦ x ∘ e
      invFun := fun y ↦ y ∘ e.symm
      left_inv := fun x ↦ funext fun j ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp }
  have hinner (x : Fin n → Bool) :
      inner ℂ (ketTilde n x) (WithLp.toLp 2 fun y : Fin n → Bool ↦ φ.ofLp (y ∘ e)) =
        inner ℂ (ketTilde n (x ∘ e)) φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, ← eB.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcomp : (y ∘ e.symm) ∘ e = y := funext fun i ↦ by simp
    change φ.ofLp ((y ∘ e.symm) ∘ e) * star ((ketTilde n x).ofLp (y ∘ e.symm)) =
      φ.ofLp y * star ((ketTilde n (x ∘ e)).ofLp y)
    rw [hcomp]
    congr 2
    rw [ketTilde_apply, ketTilde_apply, ← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ by simp
  rw [mem_barnesWallLattice_iff_ketTilde_inner, mem_barnesWallLattice_iff_ketTilde_inner]
  constructor
  · intro h y
    rcases h (y ∘ e.symm) with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hcomp : (y ∘ e.symm) ∘ e = y := funext fun i ↦ by simp
    rw [← hcomp, ← hinner (y ∘ e.symm)]
    exact hg
  · intro h x
    rcases h (x ∘ e) with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [hinner x]
    exact hg

theorem bwNorm_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (φ : Qubits n) :
    bwNorm (WithLp.toLp 2 fun x : Fin m → Bool ↦ φ.ofLp (x ∘ e)) = bwNorm φ := by
  let φ' : Qubits m := WithLp.toLp 2 fun x ↦ φ.ofLp (x ∘ e)
  let eB : (Fin m → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x ↦ x ∘ e
      invFun := fun y ↦ y ∘ e.symm
      left_inv := fun x ↦ funext fun j ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp }
  have hnorm (c : ℂ) : ‖c • φ'‖ ^ 2 = ‖c • φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← eB.sum_comp]
    rfl
  have hmem (c : ℂ) : c • φ' ∈ barnesWallLattice m ↔ c • φ ∈ barnesWallLattice n := by
    have hsm : c • φ' = WithLp.toLp 2 fun x : Fin m → Bool ↦ (c • φ).ofLp (x ∘ e) := by
      ext x; simp [φ']
    rw [hsm]
    exact reindex_mem_barnesWallLattice_iff e (c • φ)
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨c, hc, hcmem⟩ ↦ ?_
    have h1 := bwNorm_le_of_mem (φ := φ') hc ((hmem c).mpr hcmem)
    rwa [hnorm c] at h1
  · refine le_iInf fun ⟨c, hc, hcmem⟩ ↦ ?_
    have h1 := bwNorm_le_of_mem (φ := φ) hc ((hmem c).mp hcmem)
    rwa [← hnorm c] at h1

/-- Theorem `thm_magic_props` (iii) tensor-power corollary (`main.tex:216, 555`):
`𝒩(|φ⟩^{⊗ k}) = 𝒩(|φ⟩)^k` whenever `φ ≠ 0` and `𝒩(|φ⟩) < ∞`. -/
theorem bwNorm_tensorPower {m : ℕ} {φ : Qubits m} (hφ0 : φ ≠ 0) (hφ : bwNorm φ < ⊤) (k : ℕ) :
    bwNorm (tensorPower φ k) = bwNorm φ ^ k := by
  induction k with
  | zero =>
    have hunit : IsStabilizerState (tensorPower φ 0) := by
      have heq : tensorPower φ 0 = ketZero (m * 0) := by
        ext x
        rw [tensorPower_apply, Finset.univ_eq_empty, Finset.prod_empty, ketZero_eq_ket, ket_apply]
        have hx : x = fun _ ↦ false := funext fun i ↦ Fin.elim0 (by simpa using i)
        simp [hx]
      rw [heq]
      exact isStabilizerState_ketZero _
    rw [pow_zero, bwNorm_eq_one_iff (by
      intro h0; have := hunit.norm_eq_one; simp [h0] at this)]
    exact ⟨1, one_ne_zero, by simpa using hunit⟩
  | succ k ih =>
    let eSum : Fin k ⊕ Unit ≃ Fin (k + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last k)
        invFun := Fin.lastCases (Sum.inr ()) Sum.inl
        left_inv := fun s ↦ by cases s <;> simp
        right_inv := fun j ↦ by refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp }
    let e : Fin (m * k + m) ≃ Fin (m * (k + 1)) :=
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr finProdFinEquiv.symm (Equiv.prodPUnit (Fin m)).symm).trans
          ((Equiv.prodSumDistrib (Fin m) (Fin k) Unit).symm.trans
            ((Equiv.prodCongrRight fun _ ↦ eSum).trans finProdFinEquiv)))
    have he_left (i : Fin m) (j : Fin k) :
        e (Fin.castAdd m (finProdFinEquiv (i, j))) = finProdFinEquiv (i, j.castSucc) := by
      simp [e, eSum, ← finSumFinEquiv_apply_left]
    have he_right (i : Fin m) :
        e (Fin.natAdd (m * k) i) = finProdFinEquiv (i, Fin.last k) := by
      simp [e, eSum, ← finSumFinEquiv_apply_right]
    have htp : tensorPower φ (k + 1) =
        WithLp.toLp 2 fun x : Fin (m * (k + 1)) → Bool ↦
          (tensorState (tensorPower φ k) φ).ofLp (x ∘ e) := by
      ext x
      rw [tensorPower_apply, Fin.prod_univ_castSucc]
      simp only [tensorState_apply, tensorPower_apply]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        refine congrArg φ.ofLp (funext fun i ↦ ?_)
        change x (finProdFinEquiv (i, j.castSucc)) =
          x (e (Fin.castAdd m (finProdFinEquiv (i, j))))
        rw [he_left]
      · refine congrArg φ.ofLp (funext fun i ↦ ?_)
        change x (finProdFinEquiv (i, Fin.last k)) = x (e (Fin.natAdd (m * k) i))
        rw [he_right]
    have htp0 : tensorPower φ k ≠ 0 := by
      intro h0
      have := norm_tensorPower φ k
      rw [h0, norm_zero] at this
      exact pow_ne_zero k (norm_ne_zero_iff.mpr hφ0) this.symm
    have htp_lt : bwNorm (tensorPower φ k) < ⊤ := by
      rw [ih]; exact ENNReal.pow_lt_top hφ
    rw [htp, bwNorm_reindex e, bwNorm_tensorState htp0 hφ0 htp_lt hφ, ih, pow_succ]

/-- Theorem `thm_magic_props` (iv) (`main.tex:217, 556`): for any unit non-stabilizer state `φ`,
`𝒩(|φ⟩^{⊗ k}) = 2^{Ω(k)}`, i.e., there exists `c > 0` such that `2^{c k} ≤ 𝒩(|φ⟩^{⊗ k})` for all
`k : ℕ`. -/
theorem bwNorm_tensorPower_exp_growth {m : ℕ} {φ : Qubits m} (hφ : ‖φ‖ = 1)
    (hnonstab : ¬ IsStabilizerStateUpToPhase φ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (c * (k : ℝ))) ≤ bwNorm (tensorPower φ k) := by
  have hφ0 : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ]; norm_num)
  by_cases hlt : bwNorm φ < ⊤
  · have hgt1 : 1 < bwNorm φ := by
      have hge := one_le_bwNorm hφ0
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact absurd ((bwNorm_eq_one_iff_isStabilizerStateUpToPhase hφ).mp heq.symm) hnonstab
      · exact hgt
    let r : ℝ := (bwNorm φ).toReal
    have hr_gt1 : 1 < r := by
      dsimp only [r]
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono hlt.ne hgt1
    let c : ℝ := Real.logb 2 r
    have hc_pos : 0 < c := Real.logb_pos (by norm_num) hr_gt1
    refine ⟨c, hc_pos, fun k ↦ ?_⟩
    rw [bwNorm_tensorPower hφ0 hlt k]
    have hpow : (2 : ℝ) ^ (c * (k : ℝ)) = r ^ k := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
    rw [hpow, ENNReal.ofReal_pow (by linarith : 0 ≤ r), ENNReal.ofReal_toReal hlt.ne]
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
      have htp0 : tensorPower φ 0 ≠ 0 := by
        intro h0
        have := norm_tensorPower φ 0
        rw [h0, norm_zero, pow_zero] at this
        norm_num at this
      exact one_le_bwNorm htp0
    | succ k =>
      have htop : bwNorm (tensorPower φ (k + 1)) = ⊤ := by
        by_contra hne
        have hlt_pow : bwNorm (tensorPower φ (k + 1)) < ⊤ := lt_top_iff_ne_top.mpr hne
        have htp0 : tensorPower φ (k + 1) ≠ 0 := by
          intro h0
          have := norm_tensorPower φ (k + 1)
          rw [h0, norm_zero, hφ, one_pow] at this
          norm_num at this
        have hrat := (bwNorm_lt_top_iff_comp_ratios_mem_gaussianField htp0).mp hlt_pow
        apply hlt
        rw [bwNorm_lt_top_iff_comp_ratios_mem_gaussianField hφ0]
        intro x y hy
        let x' : Fin (m * (k + 1)) → Bool := fun idx ↦
          if (finProdFinEquiv.symm idx).2 = 0 then x (finProdFinEquiv.symm idx).1
          else y (finProdFinEquiv.symm idx).1
        let y' : Fin (m * (k + 1)) → Bool := fun idx ↦ y (finProdFinEquiv.symm idx).1
        have hy'_val : (tensorPower φ (k + 1)).ofLp y' = φ.ofLp y ^ (k + 1) := by
          rw [tensorPower_apply]
          have hterm (j : Fin (k + 1)) :
              φ.ofLp (fun i ↦ y' (finProdFinEquiv (i, j))) = φ.ofLp y :=
            congrArg φ.ofLp (funext fun i ↦ by dsimp only [y']; rw [Equiv.symm_apply_apply])
          simp [hterm]
        have hx'_val : (tensorPower φ (k + 1)).ofLp x' = φ.ofLp x * φ.ofLp y ^ k := by
          rw [tensorPower_apply, Fin.prod_univ_succ]
          congr 1
          · exact congrArg φ.ofLp (funext fun i ↦ by
              dsimp only [x']; rw [Equiv.symm_apply_apply]; simp)
          · have hterm (j : Fin k) :
                φ.ofLp (fun i ↦ x' (finProdFinEquiv (i, j.succ))) = φ.ofLp y :=
              congrArg φ.ofLp (funext fun i ↦ by
                dsimp only [x']; rw [Equiv.symm_apply_apply]; simp [Fin.succ_ne_zero])
            simp [hterm]
        have hy'_ne : (tensorPower φ (k + 1)).ofLp y' ≠ 0 := by
          rw [hy'_val]; exact pow_ne_zero (k + 1) hy
        have hdiv : (tensorPower φ (k + 1)).ofLp x' / (tensorPower φ (k + 1)).ofLp y' =
            φ.ofLp x / φ.ofLp y := by
          rw [hx'_val, hy'_val, pow_succ']
          have hyk : φ.ofLp y ^ k ≠ 0 := pow_ne_zero k hy
          field_simp [hy, hyk]
        rw [← hdiv]
        exact hrat x' y' hy'_ne
      rw [htop]
      exact le_top


/-- Theorem `thm_magic_props` (vii) (`main.tex:220, 559, 594`): either `𝒩(|φ⟩) = ∞` or
`𝒩(|φ⟩) = c / (1 + i)^n` for some `c ∈ ℤ[i]`. -/
theorem bwNorm_eq_top_or_gaussianInt_div {n : ℕ} (φ : Qubits n) :
    bwNorm φ = ⊤ ∨
      ∃ c : GaussianInt, ((bwNorm φ).toReal : ℂ) = (c : ℂ) / (1 + Complex.I) ^ n := by
  by_cases hφ0 : φ = 0
  · right
    refine ⟨0, ?_⟩
    have h0 : bwNorm (0 : Qubits n) = 0 := by
      refine le_antisymm ?_ bot_le
      have h := bwNorm_le_of_mem_self (barnesWallLattice n).zero_mem
      simpa using h
    rw [hφ0, h0]
    simp
  · by_cases hlt : bwNorm φ < ⊤
    · right
      obtain ⟨a, _, hmin, hbw⟩ := exists_propMinimal_of_bwNorm_lt_top hφ0 hlt
      obtain ⟨g, hg⟩ := norm_sq_mul_one_add_I_pow_mem_gaussianInt hmin.1
      refine ⟨g, ?_⟩
      rw [hbw, ENNReal.toReal_ofReal (sq_nonneg _),
        eq_div_iff (pow_ne_zero n one_add_I_ne_zero)]
      exact hg
    · exact Or.inl (top_le_iff.mp (le_of_not_gt hlt))


end Papers.arxiv_2503_04101

end
