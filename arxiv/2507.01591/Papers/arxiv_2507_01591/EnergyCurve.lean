module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import Papers.arxiv_2507_01591.Defs

import PaperLib.Analysis.LatticeSobolev.GagliardoNirenberg
import Papers.arxiv_2507_01591.EulerLagrange

/-!
# Ground-State Energy Curve and Excitation Threshold

This module establishes the analytical properties of the constrained minimization curve
$m \mapsto E_m = \inf_{u \in S_m} I(u)$ and the existence and uniqueness of the excitation
threshold $m^* \in [0, +\infty]$ from Section 3 of Zhentao He, Chao Ji, and Yifan Tao, *Existence
of normalized solutions to nonlinear Schrödinger equations on lattice graphs*
(`arXiv:2507.01591v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_01591.exists_neg_mul_le_energyFunctional_massSphere`,
  `Papers.arxiv_2507_01591.bddBelow_energyFunctional_massSphere`,
  `Papers.arxiv_2507_01591.minEnergy_le_zero`,
  `Papers.arxiv_2507_01591.bddBelow_and_minEnergy_le_zero`: explicit linear-in-mass lower bound
  $I(u) \ge -C m$ on $S_m$, lower boundedness of $I$ on $S_m$, and nonpositivity $E_m \le 0$ for
  $m > 0$ via normalized flat cube test profiles.
* `Papers.arxiv_2507_01591.minEnergy_add_le`, `Papers.arxiv_2507_01591.antitoneOn_minEnergy`,
  `Papers.arxiv_2507_01591.strictAntiOn_minEnergy_of_forall_lt_zero`: subadditivity $E_{a + b} \le
  E_a + E_b$ for
  $a, b > 0$, monotonicity (non-increasingness) of $m \mapsto E_m$ on $(0, +\infty)$, and strict
  decreasingness when $E_m < 0$ for all $m > 0$.
* `Papers.arxiv_2507_01591.continuousOn_minEnergy`: continuity of $m \mapsto E_m$ on $(0,
  +\infty)$.
* `Papers.arxiv_2507_01591.excitationThreshold`,
  `Papers.arxiv_2507_01591.minEnergy_eq_zero_of_le_excitationThreshold`,
  `Papers.arxiv_2507_01591.minEnergy_lt_zero_of_excitationThreshold_lt`,
  `Papers.arxiv_2507_01591.minEnergy_lt_zero_iff_excitationThreshold_lt`,
  `Papers.arxiv_2507_01591.minEnergy_eq_zero_iff_le_excitationThreshold`,
  `Papers.arxiv_2507_01591.minEnergy_toReal_excitationThreshold`,
  `Papers.arxiv_2507_01591.eq_excitationThreshold_of_forall`,
  `Papers.arxiv_2507_01591.existsUnique_excitationThreshold`,
  `Papers.arxiv_2507_01591.excitationThreshold_eq_zero_iff`,
  `Papers.arxiv_2507_01591.excitationThreshold_eq_top_iff`: the excitation threshold $m^* \in [0,
  +\infty]$, its
  sharp characterization $E_m < 0 \iff m > m^*$, $E_{m^*} = 0$ for finite positive $m^*$, and
  uniqueness of $m^*$.

## Source correspondence

Corresponds to Section 3 (`\label{secproof}`, lines 404–582 and line 740) and Eq. `\label{eqet}`
of `arXiv:2507.01591v1`:
* Lemma 3.1 (`\label{lembounded}`, lines 406–439):
  `Papers.arxiv_2507_01591.exists_neg_mul_le_energyFunctional_massSphere`,
  `Papers.arxiv_2507_01591.bddBelow_energyFunctional_massSphere`,
  `Papers.arxiv_2507_01591.minEnergy_le_zero`,
  `Papers.arxiv_2507_01591.bddBelow_and_minEnergy_le_zero`.
* Lemma 3.2 (`\label{lemnonin0}`, lines 441–492) and Theorem 1.3 strict
  monotonicity step (line 740): `Papers.arxiv_2507_01591.minEnergy_add_le`,
  `Papers.arxiv_2507_01591.antitoneOn_minEnergy`,
  `Papers.arxiv_2507_01591.strictAntiOn_minEnergy_of_forall_lt_zero`.
* Lemma 3.3 (`\label{lemnonin}`, lines 493–581), Theorem 1.1(i) (`\label{th1}`, lines 320–326),
  and Eq. `\label{eqet}` (line 217): `Papers.arxiv_2507_01591.continuousOn_minEnergy`,
  `Papers.arxiv_2507_01591.excitationThreshold`,
  `Papers.arxiv_2507_01591.minEnergy_eq_zero_of_le_excitationThreshold`,
  `Papers.arxiv_2507_01591.minEnergy_lt_zero_of_excitationThreshold_lt`,
  `Papers.arxiv_2507_01591.minEnergy_lt_zero_iff_excitationThreshold_lt`,
  `Papers.arxiv_2507_01591.minEnergy_eq_zero_iff_le_excitationThreshold`,
  `Papers.arxiv_2507_01591.minEnergy_toReal_excitationThreshold`,
  `Papers.arxiv_2507_01591.eq_excitationThreshold_of_forall`,
  `Papers.arxiv_2507_01591.existsUnique_excitationThreshold`,
  `Papers.arxiv_2507_01591.excitationThreshold_eq_zero_iff`,
  `Papers.arxiv_2507_01591.excitationThreshold_eq_top_iff`.

## Formalization Notes

None.-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2507_01591

open LatticeSobolev

/-! ### 1. Lower Boundedness and Nonpositivity of $E_m$ -/

section BoundedAndNonpos

private lemma summable_sq_latticeH1 {N : ℕ} (u : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    u.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)

/-- Explicit linear-in-mass lower bound on $S_m$ and $E_m$: if $f \colon \mathbb{R} \to \mathbb{R}$
is continuous and satisfies $\lim_{t \to 0} f(t)/t = 0$, then for every $N \in \mathbb{N}$ and
$m \ge 0$ there exists $C > 0$ such that $-C m \le I(u)$ for all $u \in S_m$ and
$-C m \le E_m$. -/
theorem exists_neg_mul_le_energyFunctional_massSphere {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > 0, (∀ u ∈ massSphere N m, -C * m ≤ energyFunctional N f u) ∧
      -C * m ≤ minEnergy N f m := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hf1.exists_abs_le_mul hf_cont (Real.sqrt m)
  have hbound : ∀ u ∈ massSphere N m, -(C₀ / 2) * m ≤ energyFunctional N f u := by
    intro u hu
    have hpot_sum : Summable fun x : Fin N → ℤ ↦ potential f (u x) :=
      hf1.summable_potential_comp hf_cont u
    have hsq_sum : Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := summable_sq_latticeH1 u
    have htsum_le : (∑' x : Fin N → ℤ, potential f (u x)) ≤ (C₀ / 2) * m := by
      calc
        ∑' x : Fin N → ℤ, potential f (u x)
            ≤ ∑' x : Fin N → ℤ, C₀ / 2 * (u x) ^ 2 := by
          refine hpot_sum.tsum_le_tsum (fun x ↦ ?_) (hsq_sum.mul_left (C₀ / 2))
          have hux : |u x| ≤ Real.sqrt m := norm_apply_le_sqrt_of_mem_massSphere hu x
          exact (le_abs_self _).trans (hC₀ (u x) hux).2
        _ = (C₀ / 2) * ∑' x : Fin N → ℤ, (u x) ^ 2 := tsum_mul_left
        _ = (C₀ / 2) * m := by rw [mem_massSphere_iff_tsum_sq.mp hu]
    rw [energyFunctional_def]
    have hdir : 0 ≤ (1 / 2 : ℝ) * dirichletEnergy u :=
      mul_nonneg (by positivity) (dirichletEnergy_nonneg u)
    linarith
  refine ⟨C₀ / 2, half_pos hC₀_pos, hbound, ?_⟩
  rw [minEnergy_def]
  exact le_csInf ((nonempty_massSphere hm).image _) (by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu)

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is continuous and satisfies $\lim_{t \to 0} f(t)/t = 0$,
then the energy functional $I$ is bounded from below on the mass sphere $S_m$ for every
$N \in \mathbb{N}$ and $m \ge 0$. -/
theorem bddBelow_energyFunctional_massSphere {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 ≤ m) :
    BddBelow (energyFunctional N f '' massSphere N m) := by
  obtain ⟨C, _, hC, _⟩ := exists_neg_mul_le_energyFunctional_massSphere hf_cont hf1 hm
  exact ⟨-C * m, by rintro _ ⟨u, hu, rfl⟩; exact hC u hu⟩

private lemma minEnergy_le_of_mem_massSphere {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} {u : LatticeH1 N}
    (hu : u ∈ massSphere N m) :
    minEnergy N f m ≤ energyFunctional N f u := by
  rw [minEnergy_def]
  exact csInf_le (bddBelow_energyFunctional_massSphere hf_cont hf1 (nonneg_of_mem_massSphere hu))
    (Set.mem_image_of_mem _ hu)

private lemma tendsto_energyFunctional_normalizedCube {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 ≤ m) :
    Tendsto (fun k : ℕ ↦ energyFunctional N f (LatticeH1.normalizedCube N m k)) atTop (𝓝 0) := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hzero : LatticeH1.normalizedCube N 0 k = 0 := by
      ext x
      rw [LatticeH1.normalizedCube_apply]
      by_cases hx : ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)
      · simp [LatticeSobolev.normalizedCube_apply_of_mem hx]
      · simp [LatticeSobolev.normalizedCube_apply_of_notMem hx]
    simp [hzero]
  · have hdir_tend : Tendsto
        (fun k : ℕ ↦ (1 / 2 : ℝ) * dirichletEnergy (LatticeH1.normalizedCube N m k))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (N : ℝ) * m / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [LatticeH1.dirichletEnergy_normalizedCube hm_pos.le hk]
      ring
    have hpot_tend : Tendsto
        (fun k : ℕ ↦ ∑' x : Fin N → ℤ, potential f (LatticeH1.normalizedCube N m k x))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hεm : 0 < ε / (2 * m) := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hf1.tendsto_potential_div_sq (ε / (2 * m)) hεm
      have hN_pos : 0 < (N : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        linarith
      have hamp_tend : Tendsto (fun k : ℕ ↦ Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2))
          atTop (𝓝 0) := by
        have hrpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-((N : ℝ) / 2))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hN_pos).comp tendsto_natCast_atTop_atTop
        simpa [neg_div] using hrpow.const_mul (Real.sqrt m)
      have hev_amp := (tendsto_order.1 hamp_tend).2 δ hδ_pos
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hev_amp.and (eventually_ge_atTop 1))
      refine ⟨K₀, fun k hk ↦ ?_⟩
      obtain ⟨hk_amp, hk1⟩ := hK₀ k hk
      let wk : LatticeH1 N := LatticeH1.normalizedCube N m k
      have hsum_pot : Summable fun x : Fin N → ℤ ↦ potential f (wk x) :=
        hf1.summable_potential_comp hf_cont wk
      have hsum_sq : Summable fun x : Fin N → ℤ ↦ (wk x) ^ 2 := summable_sq_latticeH1 wk
      have hpt : ∀ x : Fin N → ℤ, |potential f (wk x)| ≤ ε / (2 * m) * (wk x) ^ 2 := by
        intro x
        rcases eq_or_ne (wk x) 0 with h0 | hne
        · simp [h0]
        · have habs_lt : |wk x| < δ :=
            (LatticeH1.abs_normalizedCube_le N m k x).trans_lt hk_amp
          have hq := hδ hne (by simpa [Real.dist_eq] using habs_lt)
          rw [Real.dist_eq, sub_zero, abs_div, abs_sq] at hq
          exact (div_le_iff₀ (sq_pos_of_ne_zero hne)).mp hq.le
      have hsq_eq : (∑' x : Fin N → ℤ, (wk x) ^ 2) = m := by
        rw [LatticeH1.tsum_sq_eq_norm_toLp_sq, ← latticeH1EquivLp2_apply]
        exact LatticeH1.norm_lp2_normalizedCube_sq hm_pos.le hk1
      rw [Real.dist_eq, sub_zero]
      calc
        |∑' x : Fin N → ℤ, potential f (wk x)|
            ≤ ∑' x : Fin N → ℤ, |potential f (wk x)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_pot.norm
        _ ≤ ∑' x : Fin N → ℤ, ε / (2 * m) * (wk x) ^ 2 :=
          hsum_pot.abs.tsum_le_tsum hpt (hsum_sq.mul_left (ε / (2 * m)))
        _ = ε / (2 * m) * ∑' x : Fin N → ℤ, (wk x) ^ 2 := tsum_mul_left
        _ = ε / 2 := by rw [hsq_eq]; field_simp [hm_pos.ne']
        _ < ε := half_lt_self hε
    simpa [energyFunctional_def] using hdir_tend.sub hpot_tend

/-- Nonpositivity of the ground-state energy: for $N \ge 1$, continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, and $m > 0$, we have $E_m \le 0$. -/
theorem minEnergy_le_zero {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m) :
    minEnergy N f m ≤ 0 := by
  refine ge_of_tendsto (tendsto_energyFunctional_normalizedCube hN hf_cont hf1 hm.le) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  refine minEnergy_le_of_mem_massSphere hf_cont hf1 ?_
  rw [mem_massSphere_iff]
  exact LatticeH1.norm_lp2_normalizedCube_sq hm.le hk

/-- Combined lower-boundedness and nonpositivity $-\infty < E_m \le 0$: for $N \ge 1$, continuous
$f$ satisfying $\lim_{t \to 0} f(t)/t = 0$, and $m > 0$, $I$ is bounded below on $S_m$ and
$E_m \le 0$. -/
theorem bddBelow_and_minEnergy_le_zero {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m) :
    BddBelow (energyFunctional N f '' massSphere N m) ∧ minEnergy N f m ≤ 0 :=
  ⟨bddBelow_energyFunctional_massSphere hf_cont hf1 hm.le,
    minEnergy_le_zero hN hf_cont hf1 hm⟩

end BoundedAndNonpos

/-! ### 2. Subadditivity and Monotonicity of $m \mapsto E_m$ -/

section Subadditivity

private def boxFinset (N R : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private lemma mem_boxFinset_iff {N R : ℕ} {x : Fin N → ℤ} :
    x ∈ boxFinset N R ↔ ∀ i : Fin N, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ) := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma tendsto_boxFinset_atTop (N : ℕ) :
    Tendsto (boxFinset N) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup fun x ↦ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs, fun R hR x hx ↦ ?_⟩
  rw [mem_boxFinset_iff]
  intro i
  have hle : (x i).natAbs ≤ R :=
    ((Finset.le_sup (f := fun j : Fin N ↦ (x j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun y : Fin N → ℤ ↦ Finset.univ.sup fun j ↦ (y j).natAbs) hx)).trans hR
  omega

private def boxTruncH1 {N : ℕ} (u : LatticeH1 N) (R : ℕ) : LatticeH1 N :=
  ∑ x ∈ boxFinset N R, LatticeH1.single N x (u x)

private lemma boxTruncH1_apply {N : ℕ} (u : LatticeH1 N) (R : ℕ) (y : Fin N → ℤ) :
    boxTruncH1 u R y = if y ∈ boxFinset N R then u y else 0 := by
  classical
  have hsum : ∀ s : Finset (Fin N → ℤ),
      (∑ x ∈ s, LatticeH1.single N x (u x)) y =
        ∑ x ∈ s, LatticeH1.single N x (u x) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LatticeH1.add_apply, ih]
  rw [boxTruncH1, hsum]
  by_cases hy : y ∈ boxFinset N R
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      rw [LatticeH1.single_apply, Pi.single_eq_of_ne hxy.symm]
    · exact fun h ↦ absurd hy h
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro x hx
    have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
    rw [LatticeH1.single_apply, Pi.single_eq_of_ne hxy]

private lemma mem_boxFinset_of_boxTruncH1_ne_zero {N R : ℕ} {u : LatticeH1 N} {y : Fin N → ℤ}
    (hy : boxTruncH1 u R y ≠ 0) :
    ∀ i : Fin N, -(R : ℤ) ≤ y i ∧ y i ≤ (R : ℤ) := by
  rw [← mem_boxFinset_iff]
  by_contra hnot
  exact hy (by simp [boxTruncH1_apply, hnot])

private lemma norm_lp2_boxTruncH1_sq_le {N : ℕ} (u : LatticeH1 N) (R : ℕ) :
    ‖latticeH1EquivLp2 N (boxTruncH1 u R)‖ ^ 2 ≤ ‖latticeH1EquivLp2 N u‖ ^ 2 := by
  rw [latticeH1EquivLp2_apply, latticeH1EquivLp2_apply, ← LatticeH1.tsum_sq_eq_norm_toLp_sq,
    ← LatticeH1.tsum_sq_eq_norm_toLp_sq]
  refine (summable_sq_latticeH1 (boxTruncH1 u R)).tsum_le_tsum (fun y ↦ ?_)
    (summable_sq_latticeH1 u)
  rw [boxTruncH1_apply]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg (u y)

private lemma tendsto_boxTruncH1 {N : ℕ} (u : LatticeH1 N) :
    Tendsto (boxTruncH1 u) atTop (𝓝 u) := by
  have hlp : Tendsto (fun R : ℕ ↦ ∑ x ∈ boxFinset N R, lp.single 2 x (u x))
      atTop (𝓝 (latticeH1EquivLp2 N u)) :=
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) (latticeH1EquivLp2 N u)).comp
      (tendsto_boxFinset_atTop N)
  have hsymm := ((latticeH1EquivLp2 N).symm.continuous.tendsto (latticeH1EquivLp2 N u)).comp hlp
  rw [(latticeH1EquivLp2 N).symm_apply_apply u] at hsymm
  refine hsymm.congr fun R ↦ ?_
  apply (latticeH1EquivLp2 N).injective
  rw [Function.comp_apply, (latticeH1EquivLp2 N).apply_symm_apply, boxTruncH1, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ext y
  simp

private lemma memℓp_translate_two {N : ℕ} (u : LatticeH1 N) (z : Fin N → ℤ) :
    Memℓp (fun x : Fin N → ℤ ↦ u (x + z)) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2pos]
  exact (Equiv.addRight z).summable_iff.mpr (u.memℓp.summable h2pos)

private def translateH1 {N : ℕ} (u : LatticeH1 N) (z : Fin N → ℤ) : LatticeH1 N :=
  ⟨⟨fun x ↦ u (x + z), memℓp_translate_two u z⟩⟩

private lemma translateH1_apply {N : ℕ} (u : LatticeH1 N) (z x : Fin N → ℤ) :
    translateH1 u z x = u (x + z) :=
  rfl

private lemma norm_lp2_translateH1_sq {N : ℕ} (u : LatticeH1 N) (z : Fin N → ℤ) :
    ‖latticeH1EquivLp2 N (translateH1 u z)‖ ^ 2 = ‖latticeH1EquivLp2 N u‖ ^ 2 := by
  rw [latticeH1EquivLp2_apply, latticeH1EquivLp2_apply, ← LatticeH1.tsum_sq_eq_norm_toLp_sq,
    ← LatticeH1.tsum_sq_eq_norm_toLp_sq]
  exact (Equiv.addRight z).tsum_eq fun x ↦ (u x) ^ 2

private lemma energyFunctional_translateH1 {N : ℕ} (f : ℝ → ℝ) (u : LatticeH1 N)
    (z : Fin N → ℤ) :
    energyFunctional N f (translateH1 u z) = energyFunctional N f u := by
  rw [energyFunctional_def, energyFunctional_def]
  have hdir : dirichletEnergy ⇑(translateH1 u z) = dirichletEnergy ⇑u :=
    dirichletEnergy_translate (⇑u) z
  have hpot : (∑' x : Fin N → ℤ, potential f (translateH1 u z x)) =
      ∑' x : Fin N → ℤ, potential f (u x) :=
    (Equiv.addRight z).tsum_eq fun x ↦ potential f (u x)
  rw [hdir, hpot]

private lemma ne_and_not_adj_of_two_le_sub {N : ℕ} {x y : Fin N → ℤ} (i : Fin N)
    (h : 2 ≤ x i - y i ∨ 2 ≤ y i - x i) :
    x ≠ y ∧ ¬ (SimpleGraph.integerLatticeGraph N).Adj x y := by
  have habs : 2 ≤ |x i - y i| := by
    rcases h with h1 | h1
    · exact h1.trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact h1.trans (le_abs_self _)
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp at habs
  · rw [SimpleGraph.integerLatticeGraph_adj_iff]
    have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - y j)) (Finset.mem_univ i)
    linarith

private lemma norm_lp2_add_sq_of_disjoint {N : ℕ} {u v : LatticeH1 N}
    (hdisj : ∀ x : Fin N → ℤ, u x = 0 ∨ v x = 0) :
    ‖latticeH1EquivLp2 N (u + v)‖ ^ 2 =
      ‖latticeH1EquivLp2 N u‖ ^ 2 + ‖latticeH1EquivLp2 N v‖ ^ 2 := by
  rw [latticeH1EquivLp2_apply, latticeH1EquivLp2_apply, latticeH1EquivLp2_apply,
    ← LatticeH1.tsum_sq_eq_norm_toLp_sq, ← LatticeH1.tsum_sq_eq_norm_toLp_sq,
    ← LatticeH1.tsum_sq_eq_norm_toLp_sq,
    ← (summable_sq_latticeH1 u).tsum_add (summable_sq_latticeH1 v)]
  refine tsum_congr fun x ↦ ?_
  rw [LatticeH1.add_apply]
  rcases hdisj x with hux | hvx
  · simp [hux]
  · simp [hvx]

private lemma energyFunctional_add_of_disjoint_adj {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {u v : LatticeH1 N}
    (hdisj : ∀ x y : Fin N → ℤ, u x ≠ 0 → v y ≠ 0 →
      x ≠ y ∧ ¬ (SimpleGraph.integerLatticeGraph N).Adj x y) :
    energyFunctional N f (u + v) = energyFunctional N f u + energyFunctional N f v := by
  have hpt_disj : ∀ x : Fin N → ℤ, u x = 0 ∨ v x = 0 := fun x ↦ by
    by_contra! h
    exact (hdisj x x h.1 h.2).1 rfl
  have hdir : dirichletEnergy ⇑(u + v) = dirichletEnergy ⇑u + dirichletEnergy ⇑v := by
    rw [LatticeH1.coe_add]
    exact dirichletEnergy_add_of_disjoint_adj u.memℓp v.memℓp hdisj
  have hpot : (∑' x : Fin N → ℤ, potential f ((u + v) x)) =
      (∑' x : Fin N → ℤ, potential f (u x)) + ∑' x : Fin N → ℤ, potential f (v x) := by
    rw [← (hf1.summable_potential_comp hf_cont u).tsum_add
      (hf1.summable_potential_comp hf_cont v)]
    refine tsum_congr fun x ↦ ?_
    rw [LatticeH1.add_apply]
    rcases hpt_disj x with hux | hvx
    · simp [hux]
    · simp [hvx]
  rw [energyFunctional_def, energyFunctional_def, energyFunctional_def, hdir, hpot]
  ring

/-- **Subadditivity of the ground-state energy**: for $N \ge 1$, continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, and all $a, b > 0$, we have $E_{a + b} \le E_a + E_b$. -/
theorem minEnergy_add_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    minEnergy N f (a + b) ≤ minEnergy N f a + minEnergy N f b := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε6 : 0 < ε / 6 := by positivity
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨_, ⟨ua, hua, rfl⟩, hua_lt⟩ := exists_lt_of_csInf_lt
    ((nonempty_massSphere ha.le).image (energyFunctional N f))
    (lt_add_of_pos_right (minEnergy N f a) hε6)
  obtain ⟨_, ⟨ub, hub, rfl⟩, hub_lt⟩ := exists_lt_of_csInf_lt
    ((nonempty_massSphere hb.le).image (energyFunctional N f))
    (lt_add_of_pos_right (minEnergy N f b) hε6)
  have hcont_I := continuous_energyFunctional (N := N) hf_cont hf1
  have htend_a : Tendsto (fun R : ℕ ↦ energyFunctional N f (boxTruncH1 ua R))
      atTop (𝓝 (energyFunctional N f ua)) :=
    (hcont_I.tendsto ua).comp (tendsto_boxTruncH1 ua)
  have htend_b : Tendsto (fun R : ℕ ↦ energyFunctional N f (boxTruncH1 ub R))
      atTop (𝓝 (energyFunctional N f ub)) :=
    (hcont_I.tendsto ub).comp (tendsto_boxTruncH1 ub)
  have hev_a : ∀ᶠ R : ℕ in atTop,
      energyFunctional N f (boxTruncH1 ua R) < minEnergy N f a + ε / 3 :=
    (tendsto_order.1 htend_a).2 _ (by linarith)
  have hev_b : ∀ᶠ R : ℕ in atTop,
      energyFunctional N f (boxTruncH1 ub R) < minEnergy N f b + ε / 3 :=
    (tendsto_order.1 htend_b).2 _ (by linarith)
  obtain ⟨R, hRa, hRb⟩ := (hev_a.and hev_b).exists
  let uaR : LatticeH1 N := boxTruncH1 ua R
  let ubR : LatticeH1 N := boxTruncH1 ub R
  have huaR_sq : ‖latticeH1EquivLp2 N uaR‖ ^ 2 ≤ a :=
    (norm_lp2_boxTruncH1_sq_le ua R).trans_eq (mem_massSphere_iff.mp hua)
  have hubR_sq : ‖latticeH1EquivLp2 N ubR‖ ^ 2 ≤ b :=
    (norm_lp2_boxTruncH1_sq_le ub R).trans_eq (mem_massSphere_iff.mp hub)
  let rem : ℝ := a + b - ‖latticeH1EquivLp2 N uaR‖ ^ 2 - ‖latticeH1EquivLp2 N ubR‖ ^ 2
  have hrem_nonneg : 0 ≤ rem := by
    change 0 ≤ a + b - ‖latticeH1EquivLp2 N uaR‖ ^ 2 - ‖latticeH1EquivLp2 N ubR‖ ^ 2
    linarith
  have hev_w : ∀ᶠ k : ℕ in atTop,
      energyFunctional N f (LatticeH1.normalizedCube N rem k) < ε / 3 :=
    (tendsto_order.1 (tendsto_energyFunctional_normalizedCube hN hf_cont hf1 hrem_nonneg)).2
      (ε / 3) hε3
  obtain ⟨k, hk_lt, hk1⟩ := (hev_w.and (eventually_ge_atTop 1)).exists
  let w : LatticeH1 N := LatticeH1.normalizedCube N rem k
  let i₀ : Fin N := ⟨0, by omega⟩
  let e₀ : Fin N → ℤ := Pi.single i₀ 1
  let K : ℕ := 2 * R + k + 3
  let uaK : LatticeH1 N := translateH1 uaR ((K : ℤ) • e₀)
  let ubK : LatticeH1 N := translateH1 ubR (-(K : ℤ) • e₀)
  have huaK_coord : ∀ x : Fin N → ℤ, uaK x ≠ 0 → x i₀ ≤ -3 := by
    intro x hx
    have hmem := (mem_boxFinset_of_boxTruncH1_ne_zero hx) i₀
    simp only [e₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hmem
    omega
  have hubK_coord : ∀ x : Fin N → ℤ, ubK x ≠ 0 → (k : ℤ) + 3 ≤ x i₀ := by
    intro x hx
    have hmem := (mem_boxFinset_of_boxTruncH1_ne_zero hx) i₀
    simp only [e₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hmem
    omega
  have hw_coord : ∀ x : Fin N → ℤ, w x ≠ 0 → 0 ≤ x i₀ ∧ x i₀ < (k : ℤ) := by
    intro x hx
    by_contra hnot
    have hnot_all : ¬ (∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)) := fun h ↦ hnot (h i₀)
    exact hx (LatticeH1.normalizedCube_apply_of_notMem hnot_all)
  have hdisj_ab : ∀ x y : Fin N → ℤ, uaK x ≠ 0 → ubK y ≠ 0 →
      x ≠ y ∧ ¬ (SimpleGraph.integerLatticeGraph N).Adj x y := by
    intro x y hux hvy
    have hx := huaK_coord x hux
    have hy := hubK_coord y hvy
    exact ne_and_not_adj_of_two_le_sub i₀ (Or.inr (by omega))
  have hdisj_abw : ∀ x y : Fin N → ℤ, (uaK + ubK) x ≠ 0 → w y ≠ 0 →
      x ≠ y ∧ ¬ (SimpleGraph.integerLatticeGraph N).Adj x y := by
    intro x y hux hwy
    have hy := hw_coord y hwy
    have h_or : uaK x ≠ 0 ∨ ubK x ≠ 0 := by
      rw [LatticeH1.add_apply] at hux
      by_contra! h0
      exact hux (by simp [h0.1, h0.2])
    rcases h_or with hua_ne | hub_ne
    · have hx := huaK_coord x hua_ne
      exact ne_and_not_adj_of_two_le_sub i₀ (Or.inr (by omega))
    · have hx := hubK_coord x hub_ne
      exact ne_and_not_adj_of_two_le_sub i₀ (Or.inl (by omega))
  let v : LatticeH1 N := uaK + ubK + w
  have hv_mass : v ∈ massSphere N (a + b) := by
    rw [mem_massSphere_iff]
    have hd1 : ∀ x, uaK x = 0 ∨ ubK x = 0 := fun x ↦ by
      by_contra! h; exact (hdisj_ab x x h.1 h.2).1 rfl
    have hd2 : ∀ x, (uaK + ubK) x = 0 ∨ w x = 0 := fun x ↦ by
      by_contra! h; exact (hdisj_abw x x h.1 h.2).1 rfl
    rw [norm_lp2_add_sq_of_disjoint hd2, norm_lp2_add_sq_of_disjoint hd1,
      norm_lp2_translateH1_sq, norm_lp2_translateH1_sq,
      LatticeH1.norm_lp2_normalizedCube_sq hrem_nonneg hk1]
    dsimp [rem]
    ring
  have hv_energy : energyFunctional N f v =
      energyFunctional N f uaR + energyFunctional N f ubR + energyFunctional N f w := by
    dsimp [v]
    rw [energyFunctional_add_of_disjoint_adj hf_cont hf1 hdisj_abw,
      energyFunctional_add_of_disjoint_adj hf_cont hf1 hdisj_ab,
      energyFunctional_translateH1, energyFunctional_translateH1]
  have hmin_le : minEnergy N f (a + b) ≤ energyFunctional N f v :=
    minEnergy_le_of_mem_massSphere hf_cont hf1 hv_mass
  linarith

/-- For $N \ge 1$ and continuous $f$ satisfying $\lim_{t \to 0} f(t)/t = 0$, the ground-state
energy curve $m \mapsto E_m$ is non-increasing on $(0, +\infty)$. -/
theorem antitoneOn_minEnergy {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    AntitoneOn (minEnergy N f) (Set.Ioi 0) := by
  intro m₁ hm₁ m₂ _ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hdiff : 0 < m₂ - m₁ := sub_pos.mpr hlt
    have hsub := minEnergy_add_le hN hf_cont hf1 (Set.mem_Ioi.mp hm₁) hdiff
    have hnonpos := minEnergy_le_zero hN hf_cont hf1 hdiff
    rw [add_sub_cancel] at hsub
    linarith

/-- If $N \ge 1$, $f$ is continuous and satisfies $\lim_{t \to 0} f(t)/t = 0$, and $E_m < 0$ for
every $m > 0$, then $m \mapsto E_m$ is strictly decreasing on $(0, +\infty)$. -/
theorem strictAntiOn_minEnergy_of_forall_lt_zero {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hneg : ∀ m : ℝ, 0 < m → minEnergy N f m < 0) :
    StrictAntiOn (minEnergy N f) (Set.Ioi 0) := by
  intro m₁ hm₁ m₂ _ hlt
  have hdiff : 0 < m₂ - m₁ := sub_pos.mpr hlt
  have hsub := minEnergy_add_le hN hf_cont hf1 (Set.mem_Ioi.mp hm₁) hdiff
  have hlt0 := hneg (m₂ - m₁) hdiff
  rw [add_sub_cancel] at hsub
  linarith

end Subadditivity

/-! ### 3. Continuity of $m \mapsto E_m$ and Unique Excitation Threshold $m^*$ -/

section ContinuityAndThreshold

private lemma abs_energyFunctional_smul_sub_le {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {M C : ℝ} (hC : 0 ≤ C)
    (hlin : ∀ t : ℝ, |t| ≤ 2 * Real.sqrt M → |f t| ≤ C * |t|)
    {u : LatticeH1 N} (hu : ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    |energyFunctional N f (α • u) - energyFunctional N f u| ≤
      (6 * (N : ℝ) * M + 2 * C * M) * |α - 1| := by
  have hsum_αu : Summable fun x : Fin N → ℤ ↦ potential f ((α • u) x) :=
    hf1.summable_potential_comp hf_cont (α • u)
  have hsum_u : Summable fun x : Fin N → ℤ ↦ potential f (u x) :=
    hf1.summable_potential_comp hf_cont u
  have hsq_u : Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := summable_sq_latticeH1 u
  have htsum_sq_le : (∑' x : Fin N → ℤ, (u x) ^ 2) ≤ M := by
    rwa [LatticeH1.tsum_sq_eq_norm_toLp_sq, ← latticeH1EquivLp2_apply]
  have hdir_le : dirichletEnergy ⇑u ≤ 4 * (N : ℝ) * M :=
    (dirichletEnergy_le_four_mul_tsum_sq u.memℓp).trans
      (mul_le_mul_of_nonneg_left htsum_sq_le (by positivity))
  have hdir_diff : |(1 / 2 : ℝ) * (dirichletEnergy ⇑(α • u) - dirichletEnergy ⇑u)| ≤
      6 * (N : ℝ) * M * |α - 1| := by
    rw [LatticeH1.coe_smul, dirichletEnergy_smul]
    have hfactor : (1 / 2 : ℝ) * (α ^ 2 * dirichletEnergy ⇑u - dirichletEnergy ⇑u) =
        (1 / 2 : ℝ) * ((α - 1) * (α + 1)) * dirichletEnergy ⇑u := by ring
    rw [hfactor, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (dirichletEnergy_nonneg u), abs_of_nonneg (by linarith : 0 ≤ α + 1)]
    have hα1 : α + 1 ≤ 3 := by linarith
    have hdir0 : 0 ≤ dirichletEnergy ⇑u := dirichletEnergy_nonneg u
    calc
      (1 / 2 : ℝ) * (|α - 1| * (α + 1)) * dirichletEnergy ⇑u
          ≤ (1 / 2 : ℝ) * (|α - 1| * 3) * (4 * (N : ℝ) * M) := by
        gcongr
      _ = 6 * (N : ℝ) * M * |α - 1| := by ring
  have hpot_pt : ∀ x : Fin N → ℤ,
      |potential f ((α • u) x) - potential f (u x)| ≤ 2 * C * |α - 1| * (u x) ^ 2 := by
    intro x
    rw [LatticeH1.smul_apply, potential_sub_potential_eq_integral hf_cont (u x) (α * u x),
      ← Real.norm_eq_abs]
    have hux_le : |u x| ≤ Real.sqrt M := by
      have h1 : |u x| ≤ ‖latticeH1EquivLp2 N u‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (latticeH1EquivLp2 N u) x
      exact h1.trans (Real.le_sqrt_of_sq_le hu)
    have hτ_bound : ∀ τ ∈ Set.uIoc (u x) (α * u x), ‖f τ‖ ≤ 2 * C * |u x| := by
      intro τ hτ
      have hτ_uIcc := Set.uIoc_subset_uIcc hτ
      have hαux_abs : |α * u x| ≤ 2 * |u x| := by
        rw [abs_mul, abs_of_nonneg hα0]
        exact mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
      have hτ_abs : |τ| ≤ 2 * |u x| := by
        rcases Set.mem_uIcc.mp hτ_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [abs_nonneg (u x), neg_abs_le (u x), neg_abs_le (α * u x)],
            by linarith [abs_nonneg (u x), le_abs_self (u x), le_abs_self (α * u x)]⟩
      have hτ_R : |τ| ≤ 2 * Real.sqrt M := hτ_abs.trans (by linarith)
      rw [Real.norm_eq_abs]
      calc
        |f τ| ≤ C * |τ| := hlin τ hτ_R
        _ ≤ C * (2 * |u x|) := mul_le_mul_of_nonneg_left hτ_abs hC
        _ = 2 * C * |u x| := by ring
    calc
      ‖∫ τ in (u x)..(α * u x), f τ‖
          ≤ (2 * C * |u x|) * |α * u x - u x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hτ_bound
      _ = (2 * C * |u x|) * (|α - 1| * |u x|) := by
        rw [show α * u x - u x = (α - 1) * u x by ring, abs_mul]
      _ = 2 * C * |α - 1| * (u x) ^ 2 := by
        have hsq : |u x| * |u x| = (u x) ^ 2 := by rw [← sq, sq_abs]
        calc
          (2 * C * |u x|) * (|α - 1| * |u x|) = 2 * C * |α - 1| * (|u x| * |u x|) := by ring
          _ = 2 * C * |α - 1| * (u x) ^ 2 := by rw [hsq]
  have hpot_diff :
      |(∑' x : Fin N → ℤ, potential f ((α • u) x)) - ∑' x : Fin N → ℤ, potential f (u x)| ≤
        2 * C * M * |α - 1| := by
    rw [← hsum_αu.tsum_sub hsum_u]
    calc
      |∑' x : Fin N → ℤ, (potential f ((α • u) x) - potential f (u x))|
          ≤ ∑' x : Fin N → ℤ, |potential f ((α • u) x) - potential f (u x)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum_αu.sub hsum_u).norm
      _ ≤ ∑' x : Fin N → ℤ, 2 * C * |α - 1| * (u x) ^ 2 :=
        (hsum_αu.sub hsum_u).abs.tsum_le_tsum hpot_pt (hsq_u.mul_left (2 * C * |α - 1|))
      _ = 2 * C * |α - 1| * ∑' x : Fin N → ℤ, (u x) ^ 2 := tsum_mul_left
      _ ≤ 2 * C * |α - 1| * M :=
        mul_le_mul_of_nonneg_left htsum_sq_le (by positivity)
      _ = 2 * C * M * |α - 1| := by ring
  have hsplit : energyFunctional N f (α • u) - energyFunctional N f u =
      (1 / 2 : ℝ) * (dirichletEnergy ⇑(α • u) - dirichletEnergy ⇑u) -
        ((∑' x : Fin N → ℤ, potential f ((α • u) x)) - ∑' x : Fin N → ℤ, potential f (u x)) := by
    rw [energyFunctional_def, energyFunctional_def]
    ring
  rw [hsplit]
  calc
    |(1 / 2 : ℝ) * (dirichletEnergy ⇑(α • u) - dirichletEnergy ⇑u) -
        ((∑' x : Fin N → ℤ, potential f ((α • u) x)) - ∑' x : Fin N → ℤ, potential f (u x))|
        ≤ |(1 / 2 : ℝ) * (dirichletEnergy ⇑(α • u) - dirichletEnergy ⇑u)| +
            |(∑' x : Fin N → ℤ, potential f ((α • u) x)) -
              ∑' x : Fin N → ℤ, potential f (u x)| := abs_sub _ _
    _ ≤ 6 * (N : ℝ) * M * |α - 1| + 2 * C * M * |α - 1| := add_le_add hdir_diff hpot_diff
    _ = (6 * (N : ℝ) * M + 2 * C * M) * |α - 1| := by ring

/-- **Continuity of the ground-state energy curve**: for every dimension $N \in \mathbb{N}$ and
every continuous nonlinearity $f \colon \mathbb{R} \to \mathbb{R}$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, the mapping $m \mapsto E_m$ is continuous on $(0, +\infty)$. -/
theorem continuousOn_minEnergy {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    ContinuousOn (minEnergy N f) (Set.Ioi 0) := by
  intro m₀ hm₀
  have hm₀_pos : 0 < m₀ := Set.mem_Ioi.mp hm₀
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hm₀_pos), ContinuousAt,
    ← tendsto_sub_nhds_zero_iff]
  let M : ℝ := 2 * m₀
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨C, hC_pos, hC⟩ := hf1.exists_abs_le_mul hf_cont (2 * Real.sqrt M)
  let K : ℝ := 6 * (N : ℝ) * M + 2 * C * M
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hbound : ∀ᶠ m : ℝ in 𝓝 m₀,
      ‖minEnergy N f m - minEnergy N f m₀‖ ≤
        K * (|Real.sqrt (m₀ / m) - 1| + |Real.sqrt (m / m₀) - 1|) := by
    have hmem : Set.Ioo (m₀ / 2) (2 * m₀) ∈ 𝓝 m₀ :=
      Ioo_mem_nhds (half_lt_self hm₀_pos) (by linarith)
    filter_upwards [hmem] with m hm
    have hm_pos : 0 < m := by linarith [hm.1]
    let α₁ : ℝ := Real.sqrt (m₀ / m)
    let α₂ : ℝ := Real.sqrt (m / m₀)
    have hα₁_le : α₁ ≤ 2 := by
      have hdiv : m₀ / m ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith [hm.1])
      exact (Real.sqrt_le_sqrt hdiv).trans hsqrt2_le
    have hα₂_le : α₂ ≤ 2 := by
      have hdiv : m / m₀ ≤ 2 := (div_le_iff₀ hm₀_pos).mpr hm.2.le
      exact (Real.sqrt_le_sqrt hdiv).trans hsqrt2_le
    have hle1 : minEnergy N f m₀ - minEnergy N f m ≤ K * |α₁ - 1| := by
      have hlow : minEnergy N f m₀ - K * |α₁ - 1| ≤ minEnergy N f m := by
        rw [minEnergy_def N f m]
        refine le_csInf ((nonempty_massSphere hm_pos.le).image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hu_M : ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ M := by
          rw [mem_massSphere_iff.mp hu]
          exact hm.2.le
        have hsmul : α₁ • u ∈ massSphere N m₀ := smul_mem_massSphere hm_pos hm₀_pos.le hu
        have hmin₀ : minEnergy N f m₀ ≤ energyFunctional N f (α₁ • u) :=
          minEnergy_le_of_mem_massSphere hf_cont hf1 hsmul
        have hdiff : |energyFunctional N f (α₁ • u) - energyFunctional N f u| ≤ K * |α₁ - 1| :=
          abs_energyFunctional_smul_sub_le hf_cont hf1 hC_pos.le
            (fun t ht ↦ (hC t ht).1) hu_M (Real.sqrt_nonneg _) hα₁_le
        linarith [(abs_le.mp hdiff).2]
      linarith
    have hle2 : minEnergy N f m - minEnergy N f m₀ ≤ K * |α₂ - 1| := by
      have hlow : minEnergy N f m - K * |α₂ - 1| ≤ minEnergy N f m₀ := by
        rw [minEnergy_def N f m₀]
        refine le_csInf ((nonempty_massSphere hm₀_pos.le).image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hu_M : ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ M := by
          rw [mem_massSphere_iff.mp hu]
          dsimp [M]
          linarith
        have hsmul : α₂ • u ∈ massSphere N m := smul_mem_massSphere hm₀_pos hm_pos.le hu
        have hmin_m : minEnergy N f m ≤ energyFunctional N f (α₂ • u) :=
          minEnergy_le_of_mem_massSphere hf_cont hf1 hsmul
        have hdiff : |energyFunctional N f (α₂ • u) - energyFunctional N f u| ≤ K * |α₂ - 1| :=
          abs_energyFunctional_smul_sub_le hf_cont hf1 hC_pos.le
            (fun t ht ↦ (hC t ht).1) hu_M (Real.sqrt_nonneg _) hα₂_le
        linarith [(abs_le.mp hdiff).2]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have h1_nonneg : 0 ≤ K * |α₁ - 1| := mul_nonneg (by dsimp [K]; positivity) (abs_nonneg _)
    have h2_nonneg : 0 ≤ K * |α₂ - 1| := mul_nonneg (by dsimp [K]; positivity) (abs_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have hcont_rhs : ContinuousAt
      (fun m : ℝ ↦ K * (|Real.sqrt (m₀ / m) - 1| + |Real.sqrt (m / m₀) - 1|)) m₀ := by
    have hc1 : ContinuousAt (fun m : ℝ ↦ |Real.sqrt (m₀ / m) - 1|) m₀ :=
      ((Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div continuousAt_id hm₀_pos.ne')).sub continuousAt_const).abs
    have hc2 : ContinuousAt (fun m : ℝ ↦ |Real.sqrt (m / m₀) - 1|) m₀ :=
      ((Real.continuous_sqrt.continuousAt.comp
        (continuousAt_id.div_const m₀)).sub continuousAt_const).abs
    exact continuousAt_const.mul (hc1.add hc2)
  have hrhs_tend : Tendsto
      (fun m : ℝ ↦ K * (|Real.sqrt (m₀ / m) - 1| + |Real.sqrt (m / m₀) - 1|)) (𝓝 m₀) (𝓝 0) := by
    have hval : K * (|Real.sqrt (m₀ / m₀) - 1| + |Real.sqrt (m₀ / m₀) - 1|) = 0 := by
      simp [div_self hm₀_pos.ne']
    simpa [hval] using hcont_rhs.tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs_tend)

/-- Excitation threshold $m^* \in [0, +\infty]$ separating the zero-energy regime $E_m = 0$
($0 < m \le m^*$) from the strictly negative regime $E_m < 0$ ($m > m^*$), defined as the
supremum in $[0, +\infty]$ of all $m > 0$ such that $E_m = 0$. -/
def excitationThreshold (N : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ m : ℝ, 0 < m ∧ minEnergy N f m = 0 ∧ x = ENNReal.ofReal m}

theorem excitationThreshold_def (N : ℕ) (f : ℝ → ℝ) :
    excitationThreshold N f =
      sSup {x : ℝ≥0∞ | ∃ m : ℝ, 0 < m ∧ minEnergy N f m = 0 ∧ x = ENNReal.ofReal m} :=
  rfl

private lemma excitationThreshold_lt_of_minEnergy_lt_zero {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m)
    (hlt : minEnergy N f m < 0) :
    excitationThreshold N f < ENNReal.ofReal m := by
  have hcont_at : ContinuousAt (minEnergy N f) m :=
    (continuousOn_minEnergy hf_cont hf1).continuousAt (isOpen_Ioi.mem_nhds hm)
  have hnhds : Set.Ioi (0 : ℝ) ∩ minEnergy N f ⁻¹' Set.Iio 0 ∈ 𝓝 m :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hm) (hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let m₁ : ℝ := m - r / 2
  have hm₁_ball : m₁ ∈ Metric.ball m r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : m₁ - m = -(r / 2) := by dsimp [m₁]; ring
    rw [this, abs_neg, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  obtain ⟨hm₁_pos, hm₁_neg⟩ := hball hm₁_ball
  have hm₁_lt_m : m₁ < m := by dsimp [m₁]; linarith
  have hsSup_le : excitationThreshold N f ≤ ENNReal.ofReal m₁ := by
    rw [excitationThreshold_def]
    refine sSup_le ?_
    rintro _ ⟨m', hm'_pos, hm'_zero, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hm₁_lt_m'
    have hanti := antitoneOn_minEnergy hN hf_cont hf1 hm₁_pos hm'_pos hm₁_lt_m'.le
    rw [hm'_zero] at hanti
    exact absurd hanti (not_le_of_gt hm₁_neg)
  exact hsSup_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hm).mpr hm₁_lt_m)

/-- Strict negativity above the excitation threshold: for $N \ge 1$, continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, and $m > 0$ with $m^* < m$, we have $E_m < 0$. -/
theorem minEnergy_lt_zero_of_excitationThreshold_lt {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m)
    (hlt : excitationThreshold N f < ENNReal.ofReal m) :
    minEnergy N f m < 0 := by
  rcases (minEnergy_le_zero hN hf_cont hf1 hm).lt_or_eq with hneg | hzero
  · exact hneg
  · exfalso
    have hle : ENNReal.ofReal m ≤ excitationThreshold N f := by
      rw [excitationThreshold_def]
      exact le_sSup ⟨m, hm, hzero, rfl⟩
    exact not_lt_of_ge hle hlt

/-- **Sharp negative-energy threshold characterization**: for $N \ge 1$, continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, and $m > 0$, $E_m < 0$ holds if and only if $m^* < m$. -/
theorem minEnergy_lt_zero_iff_excitationThreshold_lt {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m) :
    minEnergy N f m < 0 ↔ excitationThreshold N f < ENNReal.ofReal m :=
  ⟨excitationThreshold_lt_of_minEnergy_lt_zero hN hf_cont hf1 hm,
    minEnergy_lt_zero_of_excitationThreshold_lt hN hf_cont hf1 hm⟩

/-- **Sharp zero-energy threshold characterization**: for $N \ge 1$, continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, and $m > 0$, $E_m = 0$ holds if and only if $m \le m^*$. -/
theorem minEnergy_eq_zero_iff_le_excitationThreshold {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m) :
    minEnergy N f m = 0 ↔ ENNReal.ofReal m ≤ excitationThreshold N f := by
  have hle0 := minEnergy_le_zero hN hf_cont hf1 hm
  have hiff : minEnergy N f m = 0 ↔ ¬ minEnergy N f m < 0 :=
    ⟨fun h hlt ↦ hlt.ne h, fun hnot ↦ le_antisymm hle0 (not_lt.mp hnot)⟩
  rw [hiff, minEnergy_lt_zero_iff_excitationThreshold_lt hN hf_cont hf1 hm, not_lt]

/-- Vanishing of the ground-state energy at and below the excitation threshold: for $N \ge 1$,
continuous $f$ satisfying $\lim_{t \to 0} f(t)/t = 0$, and $0 < m \le m^*$, we have $E_m = 0$. -/
theorem minEnergy_eq_zero_of_le_excitationThreshold {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m)
    (hle : ENNReal.ofReal m ≤ excitationThreshold N f) :
    minEnergy N f m = 0 :=
  (minEnergy_eq_zero_iff_le_excitationThreshold hN hf_cont hf1 hm).mpr hle

/-- When the excitation threshold $m^*$ satisfies $0 < m^* < +\infty$, the ground-state energy at
$m^*$ equals zero: $E_{m^*} = 0$. -/
theorem minEnergy_toReal_excitationThreshold {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hpos : 0 < excitationThreshold N f) (hfin : excitationThreshold N f ≠ ⊤) :
    minEnergy N f (excitationThreshold N f).toReal = 0 :=
  minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1
    (ENNReal.toReal_pos hpos.ne' hfin) (by rw [ENNReal.ofReal_toReal hfin])

/-- Uniqueness characterization of `excitationThreshold`: for $N \ge 1$ and continuous $f$
satisfying $\lim_{t \to 0} f(t)/t = 0$, any $m^* \in [0, +\infty]$ satisfying $E_m = 0$ for
$0 < m \le m^*$ and $E_m < 0$ for $m > m^*$ equals `excitationThreshold N f`. -/
theorem eq_excitationThreshold_of_forall {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {mStar : ℝ≥0∞}
    (h : ∀ m : ℝ, 0 < m →
      (ENNReal.ofReal m ≤ mStar → minEnergy N f m = 0) ∧
        (mStar < ENNReal.ofReal m → minEnergy N f m < 0)) :
    mStar = excitationThreshold N f := by
  have hle_of : ∀ a b : ℝ≥0∞,
      (∀ m : ℝ, 0 < m → ENNReal.ofReal m ≤ a → minEnergy N f m = 0) →
      (∀ m : ℝ, 0 < m → b < ENNReal.ofReal m → minEnergy N f m < 0) →
      a ≤ b := by
    intro a b ha hb
    by_contra! hlt
    have hb_top : b ≠ ⊤ := ne_top_of_lt hlt
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · let m : ℝ := b.toReal + 1
      have hm_pos : 0 < m := by dsimp [m]; positivity
      have hb_lt : b < ENNReal.ofReal m := by
        rw [← ENNReal.ofReal_toReal hb_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (by dsimp [m]; linarith)
      exact (hb m hm_pos hb_lt).ne (ha m hm_pos le_top)
    · let m : ℝ := a.toReal
      have ha_pos : 0 < a := bot_le.trans_lt hlt
      have hm_pos : 0 < m := ENNReal.toReal_pos ha_pos.ne' ha_top
      have ha_eq : ENNReal.ofReal m = a := ENNReal.ofReal_toReal ha_top
      exact (hb m hm_pos (ha_eq.symm ▸ hlt)).ne (ha m hm_pos ha_eq.le)
  refine le_antisymm ?_ ?_
  · exact hle_of mStar (excitationThreshold N f)
      (fun m hm hle ↦ (h m hm).1 hle)
      (fun m hm hlt ↦ minEnergy_lt_zero_of_excitationThreshold_lt hN hf_cont hf1 hm hlt)
  · exact hle_of (excitationThreshold N f) mStar
      (fun m hm hle ↦ minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 hm hle)
      (fun m hm hlt ↦ (h m hm).2 hlt)

/-- **Existence and uniqueness of the excitation threshold**: for $N \ge 1$ and continuous $f$
satisfying $\lim_{t \to 0} f(t)/t = 0$, there exists a unique $m^* \in [0, +\infty]$ such that for
all $m > 0$, $E_m = 0$ if $m \le m^*$ and $E_m < 0$ if $m > m^*$. -/
theorem existsUnique_excitationThreshold {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    ∃! mStar : ℝ≥0∞, ∀ m : ℝ, 0 < m →
      (ENNReal.ofReal m ≤ mStar → minEnergy N f m = 0) ∧
        (mStar < ENNReal.ofReal m → minEnergy N f m < 0) :=
  ⟨excitationThreshold N f,
    fun _ hm ↦ ⟨minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 hm,
      minEnergy_lt_zero_of_excitationThreshold_lt hN hf_cont hf1 hm⟩,
    fun _ h ↦ eq_excitationThreshold_of_forall hN hf_cont hf1 h⟩

/-- Characterization of $m^* = 0$: for $N \ge 1$ and continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, we have `excitationThreshold N f = 0` if and only if $E_m < 0$ for
every $m > 0$. -/
theorem excitationThreshold_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    excitationThreshold N f = 0 ↔ ∀ m : ℝ, 0 < m → minEnergy N f m < 0 := by
  constructor
  · intro h0 m hm
    exact minEnergy_lt_zero_of_excitationThreshold_lt hN hf_cont hf1 hm
      (h0 ▸ ENNReal.ofReal_pos.mpr hm)
  · intro hneg
    refine (eq_excitationThreshold_of_forall hN hf_cont hf1 (mStar := 0) ?_).symm
    intro m hm
    exact ⟨fun hle ↦ absurd hle (not_le_of_gt (ENNReal.ofReal_pos.mpr hm)),
      fun _ ↦ hneg m hm⟩

/-- Characterization of $m^* = +\infty$: for $N \ge 1$ and continuous $f$ satisfying
$\lim_{t \to 0} f(t)/t = 0$, we have `excitationThreshold N f = ⊤` if and only if $E_m = 0$ for
every $m > 0$. -/
theorem excitationThreshold_eq_top_iff {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    excitationThreshold N f = ⊤ ↔ ∀ m : ℝ, 0 < m → minEnergy N f m = 0 := by
  constructor
  · intro htop m hm
    exact minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 hm (htop ▸ le_top)
  · intro hzero
    refine (eq_excitationThreshold_of_forall hN hf_cont hf1 (mStar := ⊤) ?_).symm
    intro m hm
    exact ⟨fun _ ↦ hzero m hm, fun hlt ↦ absurd hlt not_top_lt⟩

end ContinuityAndThreshold

end Papers.arxiv_2507_01591
