module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Srivastava, Victor Jimenez-Fernandez,
   Louis Cattafesta, Scott Dawson, "Operator theoretic causality analysis of fluid flows using
   linearized dynamics", arXiv:2506.08118 (v3), https://arxiv.org/abs/2506.08118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Papers.arxiv_2506_08118.ControlAndCouette

/-!
# Linearized Propagator Jacobians, Discrete Lyapunov Series, and Graph Reachability

Formalization of additional Section 2 (`sec:causality`) and Section 3.3 (`sec:graph`) analytical
results in `arXiv:2506.08118v3`:
- Fréchet derivative / Jacobian characterization $G^\tau_{j\to i} =
  \partial u_i^\tau / \partial u_j^0 = [\exp(\tau\mathsfbi{A})]_{ij}$
  (`sec:causality`, `eq:caus1`–`eq:caus3`).
- Invariant-subspace reduced-order projection covariance
  $\mathsfbi{U}_r^*\exp(\tau\mathsfbi{A})\mathsfbi{U}_r = \exp(\tau\tilde{\mathsfbi{A}})$
  (`sec:causality`, `eq:xtoc`).
- Convergent series solution, conjugate-transpose symmetry, and positive semidefiniteness for the
  discrete-time Lyapunov covariance equation (`sec:causality`, `eq:dlyap`).
- Non-negative graph-walk reachability equivalence $M(\alpha)_{ij} > 0 \iff \exists k,\;
  (A^k)_{ij} > 0$ (`sec:graph`, `eq:transitive`–`eq:M`).

## Main declarations

- `Papers.arxiv_2506_08118.fderiv_delayedCausality`: Fréchet derivative characterization of
  `delayedCausality`.
- `Papers.arxiv_2506_08118.exp_isometry_invariant_propagator`: reduced-order propagator
  identity on $\mathsfbi{A}$-invariant isometric subspaces.
- `Papers.arxiv_2506_08118.isDiscreteLyapunovSolution_discreteLyapunovSeries`: convergent
  series solution to the discrete-time Lyapunov covariance equation when
  $\rho(\exp(\tau\mathsfbi{A})) < 1$.
- `Papers.arxiv_2506_08118.posSemidef_discreteLyapunovSeries`: positive semidefiniteness of the
  discrete-time Lyapunov series covariance matrix.
- `Papers.arxiv_2506_08118.globalCausalityMatrix_pos_iff_exists_pow_pos_of_nonneg`: graph walk
  reachability equivalence for entrywise non-negative dynamics.

## Source correspondence

- `sec:causality` (`eq:caus1`–`eq:dlyap`, `eq:xtoc`, `main.tex`).
- `sec:graph` (`eq:transitive`–`eq:M`, `main.tex`).
-/

namespace Papers.arxiv_2506_08118

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator ENNReal

public section

/-- Section 2 (`eq:caus1`, `eq:caus3`): for the linear propagator $g^\tau(u) =
\exp(\tau\mathsfbi{A})u$, the partial derivative $\partial u_i^\tau / \partial u_j^0$ (evaluated
via the Fréchet derivative in coordinate direction $e_j$) equals `delayedCausality A τ j i`
$= [\exp(\tau\mathsfbi{A})]_{ij}$. -/
theorem fderiv_delayedCausality {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ : ℝ) (u₀ : n → ℝ) (j i : n) :
    fderiv ℝ (fun u : n → ℝ ↦ exp (τ • A) *ᵥ u) u₀ (Pi.single j 1) i =
      delayedCausality A τ j i := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap (exp (τ • A)).mulVecLin
  have hlin : (fun u : n → ℝ ↦ exp (τ • A) *ᵥ u) = L := rfl
  rw [hlin, L.fderiv]
  simp [L, delayedCausality_def, Matrix.mulVec_single]

/-- Section 2 (`eq:xtoc`): if $\mathsfbi{U}_r \in \mathbb{K}^{n \times r}$ has orthonormal columns
($\mathsfbi{U}_r^* \mathsfbi{U}_r = \mathsfbi{I}_r$) spanning an $\mathsfbi{A}$-invariant
subspace ($\mathsfbi{A}\mathsfbi{U}_r = \mathsfbi{U}_r \tilde{\mathsfbi{A}}$ with
$\tilde{\mathsfbi{A}} = \mathsfbi{U}_r^* \mathsfbi{A} \mathsfbi{U}_r$), then the reduced-order
propagator satisfies $\exp(\tau\mathsfbi{A})\mathsfbi{U}_r =
\mathsfbi{U}_r\exp(\tau\tilde{\mathsfbi{A}})$ and
$\mathsfbi{U}_r^* \exp(\tau\mathsfbi{A})\mathsfbi{U}_r = \exp(\tau\tilde{\mathsfbi{A}})$. -/
theorem exp_isometry_invariant_propagator {n r 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [RCLike 𝕜]
    (A : Matrix n n 𝕜) (Ur : Matrix n r 𝕜)
    (horth : Urᴴ * Ur = 1) (hinv : A * Ur = Ur * (Urᴴ * A * Ur)) (τ : 𝕜) :
    exp (τ • A) * Ur = Ur * exp (τ • (Urᴴ * A * Ur)) ∧
      Urᴴ * exp (τ • A) * Ur = exp (τ • (Urᴴ * A * Ur)) := by
  set At := Urᴴ * A * Ur
  have hpow : ∀ k : ℕ, (τ • A) ^ k * Ur = Ur * (τ • At) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (τ • A) ^ (k + 1) * Ur = (τ • A) ^ k * ((τ • A) * Ur) := by
          rw [pow_succ, Matrix.mul_assoc]
        _ = (τ • A) ^ k * (Ur * (τ • At)) := by
          rw [Matrix.smul_mul, hinv]
          simp only [Matrix.mul_smul]
        _ = ((τ • A) ^ k * Ur) * (τ • At) := by rw [Matrix.mul_assoc]
        _ = Ur * (τ • At) ^ (k + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  have hsumL : Summable (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ • (τ • A) ^ k) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖τ • A‖) fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      by_cases hn : Nonempty n
      · simp
      · have hEmp : IsEmpty n := not_nonempty_iff.mp hn
        simp [Subsingleton.elim (1 : Matrix n n 𝕜) 0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hkpos) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsumR : Summable (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ • (τ • At) ^ k) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖τ • At‖) fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      by_cases hr : Nonempty r
      · simp
      · have hEmp : IsEmpty r := not_nonempty_iff.mp hr
        simp [Subsingleton.elim (1 : Matrix r r 𝕜) 0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hkpos) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hL :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, (k.factorial : 𝕜)⁻¹ • (τ • A) ^ k) * Ur)
        atTop (𝓝 (exp (τ • A) * Ur)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := 𝕜)]
    have hcont : Continuous (fun M : Matrix n n 𝕜 ↦ M * Ur) := by fun_prop
    exact (hcont.tendsto _).comp hsumL.hasSum.tendsto_sum_nat
  have hR :
      Tendsto (fun N : ℕ ↦ Ur * ∑ k ∈ Finset.range N, (k.factorial : 𝕜)⁻¹ • (τ • At) ^ k)
        atTop (𝓝 (Ur * exp (τ • At))) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := 𝕜)]
    have hcont : Continuous (fun M : Matrix r r 𝕜 ↦ Ur * M) := by fun_prop
    exact (hcont.tendsto _).comp hsumR.hasSum.tendsto_sum_nat
  have heq : exp (τ • A) * Ur = Ur * exp (τ • At) := by
    refine tendsto_nhds_unique (hL.congr fun N ↦ ?_) hR
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]
  refine ⟨heq, ?_⟩
  calc
    Urᴴ * exp (τ • A) * Ur = Urᴴ * (exp (τ • A) * Ur) := by rw [Matrix.mul_assoc]
    _ = Urᴴ * (Ur * exp (τ • At)) := by rw [heq]
    _ = (Urᴴ * Ur) * exp (τ • At) := by rw [Matrix.mul_assoc]
    _ = exp (τ • At) := by rw [horth, one_mul]

/-- Conjugate-transpose symmetry of `IsDiscreteLyapunovSolution` (`eq:dlyap`): if $\mathsfbi{Q}$ is
Hermitian and $\mathsfbi{R}$ solves the discrete Lyapunov equation, then $\mathsfbi{R}^*$ also
solves it. -/
theorem IsDiscreteLyapunovSolution.conjTranspose {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A R Q : Matrix n n 𝕜} {τ : 𝕜}
    (hR : IsDiscreteLyapunovSolution A R Q τ) (hQ : Q.IsHermitian) :
    IsDiscreteLyapunovSolution A Rᴴ Q τ := by
  rw [isDiscreteLyapunovSolution_iff] at hR ⊢
  have h := congrArg Matrix.conjTranspose hR
  simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc] using h

/-- Convergent series candidate $\mathsfbi{R} = \sum_{k=0}^\infty \exp(\tau\mathsfbi{A})^k
\mathsfbi{Q} (\exp(\tau\mathsfbi{A})^*)^k$ for the discrete-time Lyapunov covariance equation
(`eq:dlyap`). -/
noncomputable def discreteLyapunovSeries {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (τ : ℝ) : Matrix n n ℝ :=
  ∑' k : ℕ, exp (τ • A) ^ k * Q * (exp (τ • A) ^ k)ᵀ

private lemma exists_pow_opNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    (Ad : Matrix n n ℝ) (hspec : spectralRadius ℂ (Ad.map Complex.ofReal) < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ‖Ad ^ m‖ < 1 := by
  have htend :
      Tendsto (fun k : ℕ ↦ (‖(Ad.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) atTop
        (𝓝 (spectralRadius ℂ (Ad.map Complex.ofReal))) :=
    spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (Ad.map Complex.ofReal)
  obtain ⟨r, hr_lt, hr_gt⟩ := exists_between hspec
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖(Ad.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) < r :=
    (tendsto_order.mp htend).2 r hr_lt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hmpos : 0 < m := by omega
  have hmlt : (‖(Ad.map Complex.ofReal) ^ m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)) < r :=
    hN m (le_max_left N 1)
  have hmap_pow : ∀ k : ℕ, (Ad.map Complex.ofReal) ^ k = (Ad ^ k).map Complex.ofReal := by
    intro k
    induction k with
    | zero =>
      ext i j
      by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [Matrix.mul_apply]
  refine ⟨m, hm1, ?_⟩
  have h1 : ‖(Ad.map Complex.ofReal) ^ m‖ < 1 := by
    have hmposR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hexp : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmposR
    by_contra hge
    push Not at hge
    have hle1 : (1 : ℝ≥0∞) ≤ (‖(Ad.map Complex.ofReal) ^ m‖₊ : ℝ≥0∞) := by exact_mod_cast hge
    have hle2 : (1 : ℝ≥0∞) ≤ (‖(Ad.map Complex.ofReal) ^ m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)) :=
      ENNReal.one_le_rpow hle1 hexp
    exact not_lt_of_ge (le_trans hle2 (le_of_lt hmlt)) hr_gt
  have hnorm_eq : ‖(Ad ^ m).map Complex.ofReal‖ = ‖Ad ^ m‖ := by
    simp [Matrix.linfty_opNorm_def]
  rw [← hnorm_eq, ← hmap_pow]
  exact h1

private lemma pow_div_le_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {m : ℕ} (hmpos : 0 < m) :
    ∃ (c s : ℝ), 0 ≤ c ∧ 0 ≤ s ∧ s < 1 ∧ ∀ k : ℕ, (ρ ^ 2) ^ (k / m) ≤ c * s ^ k := by
  have hρsq_lt : ρ ^ 2 < 1 := by nlinarith
  let s : ℝ := if ρ = 0 then 1 / 2 else (ρ ^ 2) ^ (1 / (m : ℝ))
  have hmposR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hs_pos : 0 < s := by
    dsimp [s]
    split_ifs with hρ_eq
    · norm_num
    · exact Real.rpow_pos_of_pos (sq_pos_of_ne_zero hρ_eq) _
  have hs_lt : s < 1 := by
    dsimp [s]
    split_ifs with hρ_eq
    · norm_num
    · exact Real.rpow_lt_one (sq_nonneg ρ) hρsq_lt (one_div_pos.mpr hmposR)
  have hρsq_le_sm : ρ ^ 2 ≤ s ^ m := by
    dsimp [s]
    split_ifs with hρ_eq
    · simp [hρ_eq]
    · rw [← Real.rpow_natCast ((ρ ^ 2) ^ (1 / (m : ℝ))), ← Real.rpow_mul (sq_nonneg ρ),
        one_div_mul_cancel (ne_of_gt hmposR), Real.rpow_one]
  refine ⟨(s ^ m)⁻¹, s, inv_nonneg.mpr (pow_nonneg (le_of_lt hs_pos) _), le_of_lt hs_pos,
    hs_lt, fun k ↦ ?_⟩
  have hk_le : k ≤ m * (k / m) + m := by
    have := Nat.div_add_mod k m
    have := Nat.mod_lt k hmpos
    omega
  have h1 : (ρ ^ 2) ^ (k / m) ≤ (s ^ m) ^ (k / m) := pow_le_pow_left₀ (sq_nonneg ρ) hρsq_le_sm _
  have h2 : s ^ (m * (k / m) + m) ≤ s ^ k :=
    pow_le_pow_of_le_one (le_of_lt hs_pos) (le_of_lt hs_lt) hk_le
  have hsm_ne : s ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt hs_pos)
  calc
    (ρ ^ 2) ^ (k / m) ≤ (s ^ m) ^ (k / m) := h1
    _ = s ^ (m * (k / m)) := (pow_mul s m (k / m)).symm
    _ = (s ^ m)⁻¹ * (s ^ (m * (k / m)) * s ^ m) := by
      rw [mul_comm (s ^ (m * (k / m))), ← mul_assoc, inv_mul_cancel₀ hsm_ne, one_mul]
    _ = (s ^ m)⁻¹ * s ^ (m * (k / m) + m) := by rw [← pow_add]
    _ ≤ (s ^ m)⁻¹ * s ^ k :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (pow_nonneg (le_of_lt hs_pos) _))

private lemma norm_entry_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) :
    ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hrow : ‖M i j‖₊ ≤ ∑ l : n, ‖M i l‖₊ :=
    Finset.single_le_sum (f := fun l ↦ ‖M i l‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  have hsup : (∑ l : n, ‖M i l‖₊) ≤ Finset.univ.sup fun r : n ↦ ∑ l : n, ‖M r l‖₊ :=
    Finset.le_sup (f := fun r : n ↦ ∑ l : n, ‖M r l‖₊) (Finset.mem_univ i)
  exact_mod_cast hrow.trans hsup

private lemma norm_transpose_le_card_mul_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ‖Mᵀ‖ ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hsup :
      (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖Mᵀ i j‖₊) ≤
        ⟨(Fintype.card n : ℝ) * ‖M‖, by positivity⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    refine NNReal.coe_le_coe.mp ?_
    push_cast
    calc
      ∑ j : n, ‖Mᵀ i j‖ ≤ ∑ _j : n, ‖M‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_entry_le_opNorm M j i
      _ = (Fintype.card n : ℝ) * ‖M‖ := by simp
  exact_mod_cast hsup

private lemma norm_pow_mul_transpose_le {n : Type*} [Fintype n] [DecidableEq n]
    (Ad Q : Matrix n n ℝ) (k : ℕ) :
    ‖Ad ^ k * Q * (Ad ^ k)ᵀ‖ ≤ ‖Ad ^ k‖ ^ 2 * ((Fintype.card n : ℝ) * ‖Q‖) := by
  have htr : ‖(Ad ^ k)ᵀ‖ ≤ (Fintype.card n : ℝ) * ‖Ad ^ k‖ :=
    norm_transpose_le_card_mul_opNorm (Ad ^ k)
  calc
    ‖Ad ^ k * Q * (Ad ^ k)ᵀ‖ ≤ ‖Ad ^ k * Q‖ * ‖(Ad ^ k)ᵀ‖ := norm_mul_le _ _
    _ ≤ (‖Ad ^ k‖ * ‖Q‖) * ((Fintype.card n : ℝ) * ‖Ad ^ k‖) := by
      gcongr
      exact norm_mul_le _ _
    _ = ‖Ad ^ k‖ ^ 2 * ((Fintype.card n : ℝ) * ‖Q‖) := by ring

private lemma exists_opNorm_pow_geom_bound {n : Type*} [Fintype n] [DecidableEq n]
    (Ad : Matrix n n ℝ) (hspec : spectralRadius ℂ (Ad.map Complex.ofReal) < 1) :
    ∃ (C s : ℝ), 0 ≤ C ∧ 0 ≤ s ∧ s < 1 ∧ ∀ k : ℕ, ‖Ad ^ k‖ ^ 2 ≤ C * s ^ k := by
  obtain ⟨m, hm1, hnorm_m⟩ := exists_pow_opNorm_lt_one Ad hspec
  have hmpos : 0 < m := by omega
  let ρ : ℝ := ‖Ad ^ m‖
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  let C₀ : ℝ := ∑ r ∈ Finset.range m, ‖Ad ^ r‖
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hpow_bound : ∀ k : ℕ, ‖Ad ^ k‖ ≤ C₀ * ρ ^ (k / m) := by
    intro k
    have hk_eq : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have hrem_le : ‖Ad ^ (k % m)‖ ≤ C₀ :=
      Finset.single_le_sum (fun r _ ↦ norm_nonneg (Ad ^ r))
        (Finset.mem_range.mpr (Nat.mod_lt k hmpos))
    by_cases hq : k / m = 0
    · have hkmod : k = k % m := by
        calc
          k = m * (k / m) + k % m := hk_eq
          _ = k % m := by rw [hq, mul_zero, zero_add]
      calc
        ‖Ad ^ k‖ = ‖Ad ^ (k % m)‖ := congrArg (fun d : ℕ ↦ ‖Ad ^ d‖) hkmod
        _ ≤ C₀ := hrem_le
        _ = C₀ * ρ ^ (k / m) := by simp [hq]
    · have hqpos : 0 < k / m := Nat.pos_of_ne_zero hq
      calc
        ‖Ad ^ k‖ = ‖(Ad ^ m) ^ (k / m) * Ad ^ (k % m)‖ := by
          conv_lhs => rw [hk_eq, pow_add, pow_mul]
        _ ≤ ‖(Ad ^ m) ^ (k / m)‖ * ‖Ad ^ (k % m)‖ := norm_mul_le _ _
        _ ≤ ρ ^ (k / m) * C₀ :=
          mul_le_mul (norm_pow_le' _ hqpos) hrem_le (norm_nonneg _) (pow_nonneg hρ_nonneg _)
        _ = C₀ * ρ ^ (k / m) := mul_comm _ _
  obtain ⟨c, s, hc0, hs0, hs1, hgeom_bound⟩ := pow_div_le_geom hρ_nonneg hnorm_m hmpos
  refine ⟨c * C₀ ^ 2, s, mul_nonneg hc0 (sq_nonneg C₀), hs0, hs1, fun k ↦ ?_⟩
  calc
    ‖Ad ^ k‖ ^ 2 ≤ (C₀ * ρ ^ (k / m)) ^ 2 := by
      gcongr
      exact hpow_bound k
    _ = (ρ ^ 2) ^ (k / m) * C₀ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (k / m) 2, pow_mul]
      ring
    _ ≤ (c * s ^ k) * C₀ ^ 2 := by gcongr; exact hgeom_bound k
    _ = (c * C₀ ^ 2) * s ^ k := by ring

private lemma summable_pow_mul_transpose_of_spectralRadius_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] (Ad Q : Matrix n n ℝ) (hspec : spectralRadius ℂ (Ad.map Complex.ofReal) < 1) :
    Summable (fun k : ℕ ↦ Ad ^ k * Q * (Ad ^ k)ᵀ) := by
  obtain ⟨C, s, hC0, hs0, hs1, hbound⟩ := exists_opNorm_pow_geom_bound Ad hspec
  let K : ℝ := C * ((Fintype.card n : ℝ) * ‖Q‖)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hs0 hs1).mul_left K)
    fun k ↦ ?_
  calc
    ‖Ad ^ k * Q * (Ad ^ k)ᵀ‖ ≤ ‖Ad ^ k‖ ^ 2 * ((Fintype.card n : ℝ) * ‖Q‖) :=
      norm_pow_mul_transpose_le Ad Q k
    _ ≤ (C * s ^ k) * ((Fintype.card n : ℝ) * ‖Q‖) := by gcongr; exact hbound k
    _ = K * s ^ k := by
      dsimp [K]
      ring

/-- Section 2 (`eq:dlyap`): when the discrete-time propagator $\exp(\tau\mathsfbi{A})$ has
spectral radius strictly less than $1$, `discreteLyapunovSeries A Q τ` satisfies the discrete-time
Lyapunov covariance equation $\exp(\tau\mathsfbi{A})\mathsfbi{R}\exp(\tau\mathsfbi{A})^* -
\mathsfbi{R} + \mathsfbi{Q} = 0$. -/
theorem isDiscreteLyapunovSolution_discreteLyapunovSeries {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (τ : ℝ)
    (hspec : spectralRadius ℂ ((exp (τ • A)).map Complex.ofReal) < 1) :
    IsDiscreteLyapunovSolution A (discreteLyapunovSeries A Q τ) Q τ := by
  let Ad := exp (τ • A)
  have hsum : Summable (fun k : ℕ ↦ Ad ^ k * Q * (Ad ^ k)ᵀ) :=
    summable_pow_mul_transpose_of_spectralRadius_lt_one Ad Q hspec
  have hshift :
      Ad * discreteLyapunovSeries A Q τ * Adᴴ =
        ∑' k : ℕ, Ad ^ (k + 1) * Q * (Ad ^ (k + 1))ᵀ := by
    have h1 :
        Ad * (∑' k : ℕ, Ad ^ k * Q * (Ad ^ k)ᵀ) =
          ∑' k : ℕ, Ad * (Ad ^ k * Q * (Ad ^ k)ᵀ) :=
      (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) Ad).map_tsum hsum
    have h2 :
        (∑' k : ℕ, Ad * (Ad ^ k * Q * (Ad ^ k)ᵀ)) * Adᵀ =
          ∑' k : ℕ, (Ad * (Ad ^ k * Q * (Ad ^ k)ᵀ)) * Adᵀ :=
      ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip Adᵀ).map_tsum (hsum.mul_left Ad)
    change Ad * (∑' k : ℕ, Ad ^ k * Q * (Ad ^ k)ᵀ) * Adᵀ = _
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ', Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [isDiscreteLyapunovSolution_iff]
  change Ad * discreteLyapunovSeries A Q τ * Adᴴ - discreteLyapunovSeries A Q τ + Q = 0
  rw [hshift]
  have hsplit := hsum.tsum_eq_zero_add
  change discreteLyapunovSeries A Q τ =
      Ad ^ 0 * Q * (Ad ^ 0)ᵀ + ∑' k : ℕ, Ad ^ (k + 1) * Q * (Ad ^ (k + 1))ᵀ at hsplit
  simp only [pow_zero, one_mul, Matrix.transpose_one, mul_one] at hsplit
  rw [hsplit]
  abel

/-- Section 2 (`eq:dlyap`): when $\mathsfbi{Q}$ is symmetric positive semidefinite and
$\rho(\exp(\tau\mathsfbi{A})) < 1$, the discrete Lyapunov series covariance matrix
`discreteLyapunovSeries A Q τ` is symmetric positive semidefinite. -/
theorem posSemidef_discreteLyapunovSeries {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (τ : ℝ)
    (hspec : spectralRadius ℂ ((exp (τ • A)).map Complex.ofReal) < 1)
    (hQ : Q.PosSemidef) :
    (discreteLyapunovSeries A Q τ).PosSemidef := by
  let Ad := exp (τ • A)
  have hsum : Summable (fun k : ℕ ↦ Ad ^ k * Q * (Ad ^ k)ᵀ) :=
    summable_pow_mul_transpose_of_spectralRadius_lt_one Ad Q hspec
  have hQT : Qᵀ = Q := hQ.isHermitian.eq
  have hsymm : (discreteLyapunovSeries A Q τ).IsHermitian := by
    ext i j
    have h1 := hsum.hasSum.tendsto_sum_nat
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ M i j - M j i) := by fun_prop
    have hlim := (hcont.tendsto (discreteLyapunovSeries A Q τ)).comp h1
    have hzero :
        ((fun M : Matrix n n ℝ ↦ M i j - M j i) ∘
          fun N : ℕ ↦ ∑ k ∈ Finset.range N, Ad ^ k * Q * (Ad ^ k)ᵀ) = 0 := by
      ext N
      simp only [Function.comp_def, Matrix.sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_symm : (Ad ^ k * Q * (Ad ^ k)ᵀ).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hQT, Matrix.mul_assoc]
      have h := congrFun (congrFun hk_symm i) j
      simp only [Matrix.transpose_apply] at h
      linarith
    rw [hzero] at hlim
    have heq0 : (discreteLyapunovSeries A Q τ) i j - (discreteLyapunovSeries A Q τ) j i = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    simp [Matrix.conjTranspose_apply, sub_eq_zero.mp heq0]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun (x : n → ℝ) ↦ ?_
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ star x ⬝ᵥ (M *ᵥ x)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    fun_prop
  have hlim := (hcont.tendsto (discreteLyapunovSeries A Q τ)).comp hsum.hasSum.tendsto_sum_nat
  refine ge_of_tendsto' hlim fun N ↦ ?_
  simp only [Function.comp_def, star_trivial, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hquad :
      x ⬝ᵥ ((Ad ^ k * Q * (Ad ^ k)ᵀ) *ᵥ x) =
        ((Ad ^ k)ᵀ *ᵥ x) ⬝ᵥ (Q *ᵥ ((Ad ^ k)ᵀ *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  simpa using hQ.dotProduct_mulVec_nonneg ((Ad ^ k)ᵀ *ᵥ x)

/-- Section 3.3 (`sec:graph`, `eq:transitive`–`eq:M`, `main.tex`): for an entrywise non-negative
matrix
$\mathsfbi{A}$ (such as a directed-graph adjacency matrix) and $\alpha > \rho(|\mathsfbi{A}|)$,
global causality $M(\alpha)_{ij} > 0$ holds if and only if there exists a walk length $k \ge 0$
such that $(\mathsfbi{A}^k)_{ij} > 0$. -/
theorem globalCausalityMatrix_pos_iff_exists_pow_pos_of_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r) (i j : n) :
    0 < globalCausalityMatrix A r i j ↔ ∃ k : ℕ, 0 < (A ^ k) i j := by
  have habs : entrywiseAbs A = A := Matrix.entrywiseAbs_eq_self_of_isEntrywiseNonneg hA
  have hnonnegM : 0 ≤ globalCausalityMatrix A r i j := globalCausalityMatrix_nonneg A hr i j
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨hnonnegM, ?_⟩⟩
  · by_contra hall
    push Not at hall
    have hzero : ∀ k : ℕ, (entrywiseAbs A ^ k) i j = 0 := by
      intro k
      rw [habs]
      exact le_antisymm (hall k) (pow_nonneg_of_nonneg hA k i j)
    exact hne.symm ((globalCausalityMatrix_eq_zero_iff A hr i j).mpr hzero)
  · intro h0
    have hzero := (globalCausalityMatrix_eq_zero_iff A hr i j).mp h0.symm k
    rw [habs] at hzero
    linarith

end

end Papers.arxiv_2506_08118
