module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import Papers.arxiv_2503_22784.EquilibriaStability

/-!
# Uniform Equilibria, Symmetry Breaking, and Large-Population Collapse

This module formalizes uniform symmetric equilibria, symmetry-breaking subspecies clusters and
friendship-graph equilibria, closed-form inter-cluster exponential decay during temporary
geographic isolation, and quantitative large-metapopulation homogenization bounds:

1. **Symmetric equilibrium stability**:
   characterization of uniform equilibria `h p * (1 - p) - (μ / m) * p = 0`, Hurwitz stability
   `h' p * (1 - p) - h p - μ / m < 0`, and local exponential stability on complete uniform
   migration networks.
2. **Symmetry breaking, temporary isolation, and large-metapopulation homogenization**:
   two-cluster subspecies equilibria (`twoClusterProximity`), friendship-graph equilibria
   (`friendshipProximity`), a `Fin 5` counterexample (`erratum5_friendship_counterexample_finFive`)
   to the printed third friendship-graph equation, continuous-feedback `N`-collapse and `Fin 5`
   joint satisfiability (`friendship_card_le_of_intransitive`,
   `exists_continuous_intransitive_friendship_finFive`), exact ODE trajectories under temporary
   geographic isolation (`hasDerivAt_twoClusterProximity_isolation`), and quantitative $O(1/N)$
   homogenization on general possibly asymmetric networks under uniformly positive effective
   migration (`abs_sub_equilibrium_le_of_effectiveMigration_bounds`).

## Main declarations

* `Papers.«arxiv-2503.22784».uniformMigration`, `Papers.«arxiv-2503.22784».uniformProximity`,
  `Papers.«arxiv-2503.22784».isProximityEquilibrium_uniform_iff`,
  `Papers.«arxiv-2503.22784».isHurwitzStable_pairJacobian_uniform_iff`,
  `Papers.«arxiv-2503.22784».exists_ball_localExpDecay_uniform`.
* `Papers.«arxiv-2503.22784».twoClusterProximity`,
  `Papers.«arxiv-2503.22784».isProximityEquilibrium_twoCluster_iff`,
  `Papers.«arxiv-2503.22784».friendshipProximity`,
  `Papers.«arxiv-2503.22784».friendshipPartner`,
  `Papers.«arxiv-2503.22784».erratum5_friendship_counterexample_finFive`,
  `Papers.«arxiv-2503.22784».isProximityEquilibrium_friendship_iff`,
  `Papers.«arxiv-2503.22784».twoCluster_inter_bound_left`,
  `Papers.«arxiv-2503.22784».twoCluster_inter_bound_right`,
  `Papers.«arxiv-2503.22784».friendship_inter_bound`,
  `Papers.«arxiv-2503.22784».friendship_card_le_of_intransitive`,
  `Papers.«arxiv-2503.22784».exists_continuous_intransitive_friendship_finFive`,
  `Papers.«arxiv-2503.22784».isolatedClusterMigration`,
  `Papers.«arxiv-2503.22784».hasDerivAt_twoClusterProximity_isolation`,
  `Papers.«arxiv-2503.22784».abs_sub_equilibrium_le_of_effectiveMigration_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Section `\label{chap:with_threshold}` and `\label{sec:subsp_clust}`,
    `\eqref{eq:sym_eq}`–`\eqref{eq:ODE_sym_eq}` and temporary geographic isolation (line 1238):
    `uniformMigration`, `uniformProximity`, `isProximityEquilibrium_uniform_iff`,
    `isHurwitzStable_pairJacobian_uniform_iff`, `isolatedClusterMigration`,
    `hasDerivAt_twoClusterProximity_isolation`.
  - Section `\label{chap:large_pops}` (lines 1286–1291): homogenization of equilibria under
    uniformly positive effective migration on possibly asymmetric networks,
    `abs_sub_equilibrium_le_of_effectiveMigration_bounds`.
  - Section `\label{sec:eq_stab}` (Supporting Information), Proposition `\ref{prop:stabcplt}`,
    Proposition `\ref{prop:sym_break_1}`, Proposition `\ref{prop:sym_break_2}`, and
    Remark `\ref{rem:sym_break}`: `isProximityEquilibrium_twoCluster_iff`,
    `isProximityEquilibrium_friendship_iff`, `twoCluster_inter_bound_left`,
    `twoCluster_inter_bound_right`, `friendship_inter_bound`,
    `friendship_card_le_of_intransitive`,
    `exists_continuous_intransitive_friendship_finFive`.

## Formalization Notes

* **Proposition B.8 (`prop:sym_break_2`, `arXiv:2503.22784v3`, lines 2013–2019)**:
  The third equation is printed with `h(p_{nofr})(1 - p_{fr} + 2 p_{fr})` in place of
  `h(p_{nofr})(1 + p_{fr} - 2 p_{nofr})` (and the prose repeats `(p_1, p_2, p_{inter})`). At any
  positive uniform equilibrium `p > 0` with `h(p) > 0` (such as `N = 5`, `h(x) = x ^ 2`,
  `μ = 1 / 4`, `m = 1`, `p = 1 / 2`), the printed third equation fails while the repaired
  equation holds (`erratum5_friendship_counterexample_finFive`).
-/

@[expose] public section

namespace Papers.arxiv_2503_22784

/-! ### 5. Stability of Uniform Symmetric Equilibria -/

section UniformEquilibria

/-- Complete uniform migration matrix with off-diagonal migration rate `m` and zero diagonal. -/
def uniformMigration (N : ℕ) (m : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then 0 else m

/-- Definitional expansion of `uniformMigration`. -/
theorem uniformMigration_def (N : ℕ) (m : ℝ) (i j : Fin N) :
    uniformMigration N m i j = if i = j then 0 else m := rfl

/-- Diagonal entries of `uniformMigration N m` equal `0`. -/
@[simp, grind =]
theorem uniformMigration_diag (N : ℕ) (m : ℝ) (i : Fin N) :
    uniformMigration N m i i = 0 :=
  ite_eq_left rfl

/-- Off-diagonal entries of `uniformMigration N m` equal `m`. -/
@[simp]
theorem uniformMigration_of_ne (N : ℕ) (m : ℝ) {i j : Fin N} (hij : i ≠ j) :
    uniformMigration N m i j = m :=
  ite_eq_right hij

/-- Uniform symmetric proximity matrix with `1` on the diagonal and `p` off the diagonal. -/
def uniformProximity (N : ℕ) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then 1 else p

/-- Definitional expansion of `uniformProximity`. -/
theorem uniformProximity_def (N : ℕ) (p : ℝ) (i j : Fin N) :
    uniformProximity N p i j = if i = j then 1 else p := rfl

/-- Diagonal entries of `uniformProximity N p` equal `1`. -/
@[simp, grind =]
theorem uniformProximity_diag (N : ℕ) (p : ℝ) (i : Fin N) :
    uniformProximity N p i i = 1 :=
  ite_eq_left rfl

/-- Off-diagonal entries of `uniformProximity N p` equal `p`. -/
@[simp]
theorem uniformProximity_of_ne (N : ℕ) (p : ℝ) {i j : Fin N} (hij : i ≠ j) :
    uniformProximity N p i j = p :=
  ite_eq_right hij

/-- Symmetry of `uniformProximity N p`. -/
theorem uniformProximity_symm (N : ℕ) (p : ℝ) (i j : Fin N) :
    uniformProximity N p i j = uniformProximity N p j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [uniformProximity_of_ne N p hij, uniformProximity_of_ne N p (Ne.symm hij)]

/-- Characterization of uniform symmetric proximity equilibria on complete migration networks
(`2 ≤ N`, `0 < m`): `IsProximityEquilibrium` holds if and only if
`h p * (1 - p) - (μ / m) * p = 0`. -/
theorem isProximityEquilibrium_uniform_iff {N : ℕ} (hN : 2 ≤ N) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    (h : ℝ → ℝ) (p : ℝ) :
    IsProximityEquilibrium μ (uniformMigration N m) h (uniformProximity N p) ↔
      h p * (1 - p) - (μ / m) * p = 0 := by
  have hdrift : ∀ {i j : Fin N}, i ≠ j →
      proximityDrift μ (uniformMigration N m) h (uniformProximity N p) i j =
        2 * m * (h p * (1 - p) - (μ / m) * p) := by
    intro i j hij
    rw [proximityDrift_eq_sum_erase μ (uniformMigration N m) h (uniformProximity_diag N p)
      (uniformProximity_symm N p) hij, uniformMigration_of_ne N m hij,
      uniformMigration_of_ne N m hij.symm, uniformProximity_of_ne N p hij]
    have hsum0 : ∑ k ∈ (Finset.univ.erase i).erase j,
        (uniformMigration N m k i * h (uniformProximity N p k i) * (uniformProximity N p k j - p) +
         uniformMigration N m k j * h (uniformProximity N p k j) * (uniformProximity N p k i - p)) =
        0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [uniformProximity_of_ne N p (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        uniformProximity_of_ne N p (Finset.mem_erase.mp hk).1]; ring
    rw [hsum0, add_zero]
    have hdiv : 2 * m * ((μ / m) * p) = 2 * μ * p := by field_simp [hm.ne']
    linarith [show (m + m) * h p * (1 - p) - 2 * μ * p =
      2 * m * (h p * (1 - p)) - 2 * μ * p by ring]
  refine ⟨fun hP ↦ ?_, fun hroot ↦ ⟨uniformProximity_diag N p, uniformProximity_symm N p,
    fun i j hij ↦ by rw [hdrift hij, hroot, mul_zero]⟩⟩
  have hij₀ : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fun heq ↦
    absurd (congrArg Fin.val heq) (by dsimp; omega)
  have hd := hP.2.2 _ _ hij₀
  rw [hdrift hij₀] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by positivity)

/-- Hurwitz stability characterization of uniform symmetric equilibria on complete migration
networks (`2 ≤ N`, `0 < m`, `0 ≤ h p`): `pairJacobian` is Hurwitz stable if and only if
`h' p * (1 - p) - h p - μ / m < 0`. -/
theorem isHurwitzStable_pairJacobian_uniform_iff {N : ℕ} (hN : 2 ≤ N) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {h h' : ℝ → ℝ} {p : ℝ} (hh : 0 ≤ h p) :
    (pairJacobian μ (uniformMigration N m) h h' (uniformProximity N p)).IsHurwitzStable ↔
      h' p * (1 - p) - h p - μ / m < 0 := by
  let M := uniformMigration N m
  let P := uniformProximity N p
  let J := pairJacobian μ M h h' P
  have hcol_sum : ∀ u : Fin N, ∑ k : Fin N, M k u * h (P k u) = ((N : ℝ) - 1) * (m * h p) := by
    intro u
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hdiag_u : M u u * h (P u u) = 0 := by simp [M]
    have herase_u : ∑ k ∈ Finset.univ.erase u, M k u * h (P k u) =
        ∑ _k ∈ Finset.univ.erase u, m * h p := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hku : k ≠ u := (Finset.mem_erase.mp hk).1
      simp [M, P, hku]
    rw [hdiag_u, zero_add, herase_u, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hoff_entry : ∀ e₁ e₂ : SymPair N, e₁ ≠ e₂ →
      J e₁ e₂ = ∑ k ∈ ((Finset.univ.erase e₁.1.1).erase e₁.1.2).attach,
        ((if mkSymPair k.1 e₁.1.1 (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
            m * h p else 0) +
         (if mkSymPair k.1 e₁.1.2 (Finset.mem_erase.mp k.2).1 = e₂ then
            m * h p else 0)) := by
    intro e₁ e₂ hne
    dsimp only [J]
    rw [pairJacobian_of_ne_eq_sum μ M h h' P hne]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj := (Finset.mem_erase.mp k.2).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
    have hij := e₁.2.ne
    simp only [M, P, uniformMigration_of_ne N m hki, uniformMigration_of_ne N m hkj,
      uniformProximity_of_ne N p hki, uniformProximity_of_ne N p hkj,
      uniformProximity_of_ne N p hij, sub_self, mul_zero, zero_add]
  have hoff_nonneg : ∀ e₁ e₂ : SymPair N, e₁ ≠ e₂ → 0 ≤ J e₁ e₂ := by
    intro e₁ e₂ hne
    rw [hoff_entry e₁ e₂ hne]
    refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_ <;>
      · split_ifs
        · exact mul_nonneg hm.le hh
        · exact le_rfl
  have hrow_sum : ∀ e₁ : SymPair N,
      J e₁ e₁ + ∑ e₂ ∈ Finset.univ.erase e₁, J e₁ e₂ =
        2 * m * (h' p * (1 - p) - h p - μ / m) := by
    intro e₁
    set i := e₁.1.1
    set j := e₁.1.2
    have hij : i ≠ j := e₁.2.ne
    set S : Finset (Fin N) := (Finset.univ.erase i).erase j
    have hdiag : J e₁ e₁ =
        2 * m * h' p * (1 - p) - (2 * (((N : ℝ) - 1) * (m * h p)) + 2 * μ) := by
      dsimp only [J]
      rw [pairJacobian_diag, Finset.sum_add_distrib, hcol_sum i, hcol_sum j]
      dsimp only [M, P]
      rw [uniformMigration_of_ne N m hij, uniformMigration_of_ne N m hij.symm,
        uniformProximity_of_ne N p hij]
      ring
    have hoff_eq : ∑ e₂ ∈ Finset.univ.erase e₁, J e₁ e₂ =
        ((N : ℝ) - 2) * (2 * m * h p) := by
      have hrew : ∑ e₂ ∈ Finset.univ.erase e₁, J e₁ e₂ =
          ∑ e₂ ∈ Finset.univ.erase e₁, ∑ k ∈ S.attach,
            ((if mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
                m * h p else 0) +
             (if mkSymPair k.1 j (Finset.mem_erase.mp k.2).1 = e₂ then
                m * h p else 0)) :=
        Finset.sum_congr rfl fun e₂ he₂ ↦ hoff_entry e₁ e₂ (Finset.mem_erase.mp he₂).1.symm
      rw [hrew, Finset.sum_comm]
      have hinner : ∀ k : S,
          ∑ e₂ ∈ Finset.univ.erase e₁,
            ((if mkSymPair k.1 i (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1 = e₂ then
                m * h p else 0) +
             (if mkSymPair k.1 j (Finset.mem_erase.mp k.2).1 = e₂ then
                m * h p else 0)) = 2 * m * h p := by
        intro k
        have hkj := (Finset.mem_erase.mp k.2).1
        have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
        have hmem_i : mkSymPair k.1 i hki ∈ Finset.univ.erase e₁ := by
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
          rcases (mkSymPair_eq_iff k.1 i hki e₁).mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hij h2
          · exact hkj h1
        have hmem_j : mkSymPair k.1 j hkj ∈ Finset.univ.erase e₁ := by
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
          rcases (mkSymPair_eq_iff k.1 j hkj e₁).mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hki h1
          · exact hij h2.symm
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq (Finset.univ.erase e₁) _,
          Finset.sum_ite_eq (Finset.univ.erase e₁) _, ite_eq_left hmem_i, ite_eq_left hmem_j]
        ring
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_attach]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hcard : S.card = N - 2 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [hcard, nsmul_eq_mul, Nat.cast_sub hN]
      norm_num
    rw [hdiag, hoff_eq]
    have hdiv : 2 * m * (μ / m) = 2 * μ := by field_simp [hm.ne']
    linarith [show 2 * m * h' p * (1 - p) - (2 * (((N : ℝ) - 1) * (m * h p)) + 2 * μ) +
      ((N : ℝ) - 2) * (2 * m * h p) =
      2 * m * (h' p * (1 - p) - h p) - 2 * μ by ring]
  constructor
  · intro hJ
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hJ
    let e₀ : SymPair N := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩
    let v : SymPair N → ℂ := fun _ ↦ 1
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 e₀)
    have hmv : Matrix.mulVec (J.map (algebraMap ℝ ℂ)) v =
        ((2 * m * (h' p * (1 - p) - h p - μ / m) : ℝ) : ℂ) • v := by
      ext e₁
      simp only [Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul, mul_one,
        Matrix.map_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁), ← map_sum, ← map_add]
      exact congrArg (algebraMap ℝ ℂ) (hrow_sum e₁)
    have hre := hJ ((2 * m * (h' p * (1 - p) - h p - μ / m) : ℝ) : ℂ) v hv hmv
    rw [Complex.ofReal_re] at hre
    have hpos : 0 < 2 * m * (-(h' p * (1 - p) - h p - μ / m)) := by linarith
    exact neg_pos.mp (pos_of_mul_pos_right hpos (by positivity))
  · intro hneg
    refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun e₁ ↦ ?_
    rw [Matrix.offDiagRowSum_def]
    simp_rw [Real.norm_eq_abs]
    have habs : ∑ e₂ ∈ Finset.univ.erase e₁, |J e₁ e₂| =
        ∑ e₂ ∈ Finset.univ.erase e₁, J e₁ e₂ :=
      Finset.sum_congr rfl fun e₂ he₂ ↦
        abs_of_nonneg (hoff_nonneg e₁ e₂ (Finset.mem_erase.mp he₂).1.symm)
    change J e₁ e₁ + ∑ e₂ ∈ Finset.univ.erase e₁, |J e₁ e₂| < 0
    rw [habs, hrow_sum e₁]
    exact mul_neg_of_pos_of_neg (by positivity) hneg

/-- Poincaré–Lyapunov local exponential stability of a uniform symmetric equilibrium `p` on a
complete migration network when `h' p * (1 - p) - h p - μ / m < 0`. -/
theorem exists_ball_localExpDecay_uniform {N : ℕ} (hN : 2 ≤ N) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {h h' : ℝ → ℝ} {p r : ℝ} (hr : 0 < r) (hh : 0 ≤ h p)
    (hroot : h p * (1 - p) - (μ / m) * p = 0)
    (hstab : h' p * (1 - p) - h p - μ / m < 0)
    (hh_deriv : HasDerivAt h (h' p) p) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → SymPair N → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (pairDrift μ (uniformMigration N m) h (x t)) (Set.Ici 0) t) →
        ‖x 0 - matrixToPair (uniformProximity N p)‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - matrixToPair (uniformProximity N p)‖ < r ∧
          ‖x t - matrixToPair (uniformProximity N p)‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - matrixToPair (uniformProximity N p)‖ := by
  refine exists_ball_localExpDecay_of_isProximityEquilibrium μ (uniformMigration N m)
    (uniformMigration_diag N m) hr
    ((isProximityEquilibrium_uniform_iff hN μ hm h p).mpr hroot) ?_
    ((isHurwitzStable_pairJacobian_uniform_iff hN μ hm hh).mpr hstab)
  intro a b hab
  rw [uniformProximity_of_ne N p hab]
  exact hh_deriv

end UniformEquilibria

/-! ### 6. Symmetry Breaking and Large-Population Collapse -/

section SymmetryBreaking

/-- Two-cluster block-symmetric proximity matrix with within-`S` proximity `p₁`, within-`Sᶜ`
proximity `p₂`, and between-cluster proximity `p_inter`. -/
noncomputable def twoClusterProximity {N : ℕ} (S : Set (Fin N))
    (p₁ p₂ p_inter : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦
    if i = j then 1
    else @ite ℝ (i ∈ S ∧ j ∈ S) (Classical.propDecidable _) p₁
      (@ite ℝ (i ∉ S ∧ j ∉ S) (Classical.propDecidable _) p₂ p_inter)

/-- Definitional expansion of `twoClusterProximity`. -/
theorem twoClusterProximity_def {N : ℕ} (S : Set (Fin N))
    (p₁ p₂ p_inter : ℝ) (i j : Fin N) :
    twoClusterProximity S p₁ p₂ p_inter i j =
      if i = j then 1
      else @ite ℝ (i ∈ S ∧ j ∈ S) (Classical.propDecidable _) p₁
        (@ite ℝ (i ∉ S ∧ j ∉ S) (Classical.propDecidable _) p₂ p_inter) := rfl

/-- Diagonal entries of `twoClusterProximity` equal `1`. -/
@[simp, grind =]
theorem twoClusterProximity_diag {N : ℕ} (S : Set (Fin N))
    (p₁ p₂ p_inter : ℝ) (i : Fin N) :
    twoClusterProximity S p₁ p₂ p_inter i i = 1 :=
  ite_eq_left rfl

/-- Off-diagonal entries of `twoClusterProximity` inside `S × S` equal `p₁`. -/
@[simp]
theorem twoClusterProximity_of_mem {N : ℕ} (S : Set (Fin N)) (p₁ p₂ p_inter : ℝ)
    {i j : Fin N} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    twoClusterProximity S p₁ p₂ p_inter i j = p₁ := by
  rw [twoClusterProximity_def, ite_eq_right hij]; simp [hi, hj]

/-- Off-diagonal entries of `twoClusterProximity` inside `Sᶜ × Sᶜ` equal `p₂`. -/
@[simp]
theorem twoClusterProximity_of_not_mem {N : ℕ} (S : Set (Fin N)) (p₁ p₂ p_inter : ℝ)
    {i j : Fin N} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    twoClusterProximity S p₁ p₂ p_inter i j = p₂ := by
  rw [twoClusterProximity_def, ite_eq_right hij]; simp [hi, hj]

/-- Inter-cluster entries of `twoClusterProximity` from `S` to `Sᶜ` equal `p_inter`. -/
@[simp]
theorem twoClusterProximity_of_mem_not_mem {N : ℕ} (S : Set (Fin N)) (p₁ p₂ p_inter : ℝ)
    {i j : Fin N} (hi : i ∈ S) (hj : j ∉ S) :
    twoClusterProximity S p₁ p₂ p_inter i j = p_inter := by
  have hij : i ≠ j := fun h_eq ↦ hj (h_eq ▸ hi)
  rw [twoClusterProximity_def, ite_eq_right hij]; simp [hi, hj]

/-- Symmetry of `twoClusterProximity`. -/
theorem twoClusterProximity_symm {N : ℕ} (S : Set (Fin N))
    (p₁ p₂ p_inter : ℝ) (i j : Fin N) :
    twoClusterProximity S p₁ p₂ p_inter i j = twoClusterProximity S p₁ p₂ p_inter j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [twoClusterProximity_def, twoClusterProximity_def, ite_eq_right hij,
      ite_eq_right (Ne.symm hij)]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- **Two-cluster symmetry-breaking equilibrium characterization**: on a complete uniform migration
network (`0 < m`), a two-cluster proximity matrix
`twoClusterProximity (S : Set (Fin N)) p₁ p₂ p_inter` with `2 ≤ S.card` and `2 ≤ N - S.card` is a
proximity equilibrium if and only if `(p₁, p₂, p_inter)` satisfies the three-dimensional reduced
equilibrium system. -/
theorem isProximityEquilibrium_twoCluster_iff {N : ℕ} (μ : ℝ) {m : ℝ} (hm : 0 < m)
    (h : ℝ → ℝ) (S : Finset (Fin N)) (hS_low : 2 ≤ S.card) (hS_high : 2 ≤ N - S.card)
    (p₁ p₂ p_inter : ℝ) :
    IsProximityEquilibrium μ (uniformMigration N m) h
      (twoClusterProximity (S : Set (Fin N)) p₁ p₂ p_inter) ↔
      ((N - S.card : ℝ) * h p_inter * (p_inter - p₁) + h p₁ * (1 - p₁) - (μ / m) * p₁ = 0) ∧
      ((S.card : ℝ) * h p_inter * (p_inter - p₂) + h p₂ * (1 - p₂) - (μ / m) * p₂ = 0) ∧
      ((((S.card : ℝ) - 1) / 2) * h p_inter * (p₁ - p_inter) +
        (((N - S.card : ℝ) - 1) / 2) * h p_inter * (p₂ - p_inter) +
        h p_inter * (1 - p_inter) - (μ / m) * p_inter = 0) := by
  classical
  let S_set : Set (Fin N) := (S : Set (Fin N))
  let M := uniformMigration N m
  let P := twoClusterProximity S_set p₁ p₂ p_inter
  have hM_ne : ∀ {u v : Fin N}, u ≠ v → M u v = m := fun huv ↦ uniformMigration_of_ne N m huv
  have hP_diag : ∀ a, P a a = 1 := twoClusterProximity_diag S_set p₁ p₂ p_inter
  have hP_symm : ∀ a b, P a b = P b a := twoClusterProximity_symm S_set p₁ p₂ p_inter
  let Sc : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ k ∉ S)
  have hSc_card : Sc.card = N - S.card := by
    have hS_eq : (Finset.univ.filter (fun k : Fin N ↦ k ∈ S)).card = S.card := by
      congr 1; ext k; simp
    have hpart : (Finset.univ.filter (fun k : Fin N ↦ k ∈ S)).card + Sc.card = N := by
      simpa [Sc, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S))
    omega
  have hP_in : ∀ {u v : Fin N}, u ≠ v → u ∈ S → v ∈ S → P u v = p₁ :=
    fun huv hu hv ↦ twoClusterProximity_of_mem S_set p₁ p₂ p_inter huv hu hv
  have hP_out : ∀ {u v : Fin N}, u ≠ v → u ∉ S → v ∉ S → P u v = p₂ :=
    fun huv hu hv ↦ twoClusterProximity_of_not_mem S_set p₁ p₂ p_inter huv hu hv
  have hP_inter_lr : ∀ {u v : Fin N}, u ∈ S → v ∉ S → P u v = p_inter :=
    fun hu hv ↦ twoClusterProximity_of_mem_not_mem S_set p₁ p₂ p_inter hu hv
  have hP_inter_rl : ∀ {u v : Fin N}, u ∉ S → v ∈ S → P u v = p_inter :=
    fun {u v} hu hv ↦ (hP_symm u v).trans (hP_inter_lr hv hu)
  have hdrift_in : ∀ {i j : Fin N}, i ≠ j → i ∈ S → j ∈ S →
      proximityDrift μ M h P i j =
        2 * m * ((N - S.card : ℝ) * h p_inter * (p_inter - p₁) +
          h p₁ * (1 - p₁) - (μ / m) * p₁) := by
    intro i j hij hi hj
    rw [proximityDrift_eq_sum_erase μ M h hP_diag hP_symm hij, hP_in hij hi hj, hM_ne hij,
      hM_ne hij.symm]
    let S_rem := (S.erase i).erase j
    have hunion : (Finset.univ.erase i).erase j = S_rem ∪ Sc := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, S_rem, Sc,
        Finset.mem_filter]
      by_cases hki : k = i
      · subst hki; simp [hi]
      · by_cases hkj : k = j
        · subst hkj; simp [hj]
        · by_cases hkS : k ∈ S <;> simp [hki, hkj, hkS]
    have hdisj : Disjoint S_rem Sc := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      (Finset.mem_filter.mp hk2).2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk1))
    have hsum1 : ∑ k ∈ S_rem,
        (M k i * h (P k i) * (P k j - p₁) + M k j * h (P k j) * (P k i - p₁)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkS : k ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [hP_in (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 hkS hi,
          hP_in (Finset.mem_erase.mp hk).1 hkS hj]; ring
    have hsum2 : ∑ k ∈ Sc,
        (M k i * h (P k i) * (P k j - p₁) + M k j * h (P k j) * (P k i - p₁)) =
        (N - S.card : ℝ) * (2 * m * h p_inter * (p_inter - p₁)) := by
      have hconst : ∀ k ∈ Sc, M k i * h (P k i) * (P k j - p₁) +
          M k j * h (P k j) * (P k i - p₁) = 2 * m * h p_inter * (p_inter - p₁) := fun k hk ↦ by
        have hkS : k ∉ S := (Finset.mem_filter.mp hk).2
        rw [hM_ne (fun h_eq : k = i ↦ hkS (h_eq ▸ hi)), hM_ne (fun h_eq : k = j ↦ hkS (h_eq ▸ hj)),
          hP_inter_rl hkS hi, hP_inter_rl hkS hj]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSc_card, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
    rw [hunion, Finset.sum_union hdisj, hsum1, hsum2, zero_add]
    have hdiv : 2 * m * ((μ / m) * p₁) = 2 * μ * p₁ := by field_simp [hm.ne']
    linarith [show (m + m) * h p₁ * (1 - p₁) +
      ((N : ℝ) - (S.card : ℝ)) * (2 * m * h p_inter * (p_inter - p₁)) - 2 * μ * p₁ =
      2 * m * (((N : ℝ) - (S.card : ℝ)) * h p_inter * (p_inter - p₁) + h p₁ * (1 - p₁)) -
        2 * μ * p₁ by ring]
  have hdrift_out : ∀ {i j : Fin N}, i ≠ j → i ∉ S → j ∉ S →
      proximityDrift μ M h P i j =
        2 * m * ((S.card : ℝ) * h p_inter * (p_inter - p₂) +
          h p₂ * (1 - p₂) - (μ / m) * p₂) := by
    intro i j hij hi hj
    rw [proximityDrift_eq_sum_erase μ M h hP_diag hP_symm hij, hP_out hij hi hj, hM_ne hij,
      hM_ne hij.symm]
    let Sc_rem := (Sc.erase i).erase j
    have hunion : (Finset.univ.erase i).erase j = S ∪ Sc_rem := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Sc_rem, Sc,
        Finset.mem_filter]
      by_cases hki : k = i
      · subst hki; simp [hi]
      · by_cases hkj : k = j
        · subst hkj; simp [hj]
        · by_cases hkS : k ∈ S <;> simp [hki, hkj, hkS]
    have hdisj : Disjoint S Sc_rem := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk2))).2 hk1
    have hsum1 : ∑ k ∈ S,
        (M k i * h (P k i) * (P k j - p₂) + M k j * h (P k j) * (P k i - p₂)) =
        (S.card : ℝ) * (2 * m * h p_inter * (p_inter - p₂)) := by
      have hconst : ∀ k ∈ S, M k i * h (P k i) * (P k j - p₂) +
          M k j * h (P k j) * (P k i - p₂) = 2 * m * h p_inter * (p_inter - p₂) := fun k hkS ↦ by
        rw [hM_ne (fun h_eq : k = i ↦ hi (h_eq ▸ hkS)), hM_ne (fun h_eq : k = j ↦ hj (h_eq ▸ hkS)),
          hP_inter_lr hkS hi, hP_inter_lr hkS hj]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ k ∈ Sc_rem,
        (M k i * h (P k i) * (P k j - p₂) + M k j * h (P k j) * (P k i - p₂)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkS : k ∉ S :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).2
        rw [hP_out (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 hkS hi,
          hP_out (Finset.mem_erase.mp hk).1 hkS hj]; ring
    rw [hunion, Finset.sum_union hdisj, hsum1, hsum2, add_zero]
    have hdiv : 2 * m * ((μ / m) * p₂) = 2 * μ * p₂ := by field_simp [hm.ne']
    linarith [show (m + m) * h p₂ * (1 - p₂) +
      (S.card : ℝ) * (2 * m * h p_inter * (p_inter - p₂)) - 2 * μ * p₂ =
      2 * m * ((S.card : ℝ) * h p_inter * (p_inter - p₂) + h p₂ * (1 - p₂)) - 2 * μ * p₂ by ring]
  have hdrift_inter : ∀ {i j : Fin N}, i ∈ S → j ∉ S →
      proximityDrift μ M h P i j =
        2 * m * ((((S.card : ℝ) - 1) / 2) * h p_inter * (p₁ - p_inter) +
          (((N - S.card : ℝ) - 1) / 2) * h p_inter * (p₂ - p_inter) +
          h p_inter * (1 - p_inter) - (μ / m) * p_inter) := by
    intro i j hi hj
    have hij : i ≠ j := fun h_eq ↦ hj (h_eq ▸ hi)
    rw [proximityDrift_eq_sum_erase μ M h hP_diag hP_symm hij, hP_inter_lr hi hj, hM_ne hij,
      hM_ne hij.symm]
    have hunion : (Finset.univ.erase i).erase j = S.erase i ∪ Sc.erase j := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Sc,
        Finset.mem_filter]
      by_cases hki : k = i
      · subst hki; simp [hij, hi]
      · by_cases hkj : k = j
        · subst hkj; simp [hj]
        · by_cases hkS : k ∈ S <;> simp [hki, hkj, hkS]
    have hdisj : Disjoint (S.erase i) (Sc.erase j) := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk2)).2 (Finset.mem_of_mem_erase hk1)
    have hsum1 : ∑ k ∈ S.erase i, (M k i * h (P k i) * (P k j - p_inter) +
        M k j * h (P k j) * (P k i - p_inter)) =
        ((S.card : ℝ) - 1) * (m * h p_inter * (p₁ - p_inter)) := by
      have hconst : ∀ k ∈ S.erase i, M k i * h (P k i) * (P k j - p_inter) +
          M k j * h (P k j) * (P k i - p_inter) = m * h p_inter * (p₁ - p_inter) := fun k hk ↦ by
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk
        rw [hM_ne (Finset.mem_erase.mp hk).1, hM_ne (fun h_eq : k = j ↦ hj (h_eq ▸ hkS)),
          hP_in (Finset.mem_erase.mp hk).1 hkS hi, hP_inter_lr hkS hj]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hi,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum2 : ∑ k ∈ Sc.erase j, (M k i * h (P k i) * (P k j - p_inter) +
        M k j * h (P k j) * (P k i - p_inter)) =
        (((N - S.card : ℝ) - 1)) * (m * h p_inter * (p₂ - p_inter)) := by
      have hj_Sc : j ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hconst : ∀ k ∈ Sc.erase j, M k i * h (P k i) * (P k j - p_inter) +
          M k j * h (P k j) * (P k i - p_inter) = m * h p_inter * (p₂ - p_inter) := fun k hk ↦ by
        have hkS : k ∉ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
        rw [hM_ne (fun h_eq : k = i ↦ hkS (h_eq ▸ hi)), hM_ne (Finset.mem_erase.mp hk).1,
          hP_inter_rl hkS hi, hP_out (Finset.mem_erase.mp hk).1 hkS hj]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hj_Sc, hSc_card,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hunion, Finset.sum_union hdisj, hsum1, hsum2]
    have hdiv : 2 * m * ((μ / m) * p_inter) = 2 * μ * p_inter := by field_simp [hm.ne']
    linarith [show (m + m) * h p_inter * (1 - p_inter) +
      (((S.card : ℝ) - 1) * (m * h p_inter * (p₁ - p_inter)) +
        ((N : ℝ) - (S.card : ℝ) - 1) * (m * h p_inter * (p₂ - p_inter))) - 2 * μ * p_inter =
      2 * m * ((((S.card : ℝ) - 1) / 2) * h p_inter * (p₁ - p_inter) +
        (((N : ℝ) - (S.card : ℝ) - 1) / 2) * h p_inter * (p₂ - p_inter) +
        h p_inter * (1 - p_inter)) - 2 * μ * p_inter by ring]
  refine ⟨fun hP ↦ ⟨?_, ?_, ?_⟩, fun ⟨heq1, heq2, heq3⟩ ↦ ⟨hP_diag, hP_symm, fun i j hij ↦ ?_⟩⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hd := hP.2.2 i j hij; rw [hdrift_in hij hi hj] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < Sc.card)
    have hd := hP.2.2 i j hij
    rw [hdrift_out hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < Sc.card)
    have hj_not : j ∉ S := (Finset.mem_filter.mp hj).2
    have hd := hP.2.2 i j (fun h_eq ↦ hj_not (h_eq ▸ hi))
    rw [hdrift_inter hi hj_not] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [hdrift_in hij hi hj, heq1, mul_zero]
    · rw [hdrift_inter hi hj, heq3, mul_zero]
    · rw [proximityDrift_symm μ M h hP_symm, hdrift_inter hj hi, heq3, mul_zero]
    · rw [hdrift_out hij hi hj, heq2, mul_zero]

/-- Friendship-graph proximity matrix centered at `ctr` with triangle-partner involution
`partner`: center-to-outer proximity `p_ctr`, same-triangle outer proximity `p_fr`, and
different-triangle outer proximity `p_nofr`. -/
def friendshipProximity {N : ℕ} (ctr : Fin N) (partner : Fin N → Fin N)
    (p_ctr p_fr p_nofr : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦
    if i = j then 1
    else if i = ctr ∨ j = ctr then p_ctr
    else if partner i = j then p_fr
    else p_nofr

/-- Definitional expansion of `friendshipProximity`. -/
theorem friendshipProximity_def {N : ℕ} (ctr : Fin N) (partner : Fin N → Fin N)
    (p_ctr p_fr p_nofr : ℝ) (i j : Fin N) :
    friendshipProximity ctr partner p_ctr p_fr p_nofr i j =
      if i = j then 1
      else if i = ctr ∨ j = ctr then p_ctr
      else if partner i = j then p_fr
      else p_nofr := rfl

/-- Diagonal entries of `friendshipProximity` equal `1`. -/
@[simp, grind =]
theorem friendshipProximity_diag {N : ℕ} (ctr : Fin N) (partner : Fin N → Fin N)
    (p_ctr p_fr p_nofr : ℝ) (i : Fin N) :
    friendshipProximity ctr partner p_ctr p_fr p_nofr i i = 1 :=
  ite_eq_left rfl

/-- Symmetry of `friendshipProximity` when `partner` is an involution on `(· ≠ ctr)`. -/
theorem friendshipProximity_symm {N : ℕ} {ctr : Fin N} {partner : Fin N → Fin N}
    (h_invol : ∀ i ≠ ctr, partner (partner i) = i) (p_ctr p_fr p_nofr : ℝ) (i j : Fin N) :
    friendshipProximity ctr partner p_ctr p_fr p_nofr i j =
      friendshipProximity ctr partner p_ctr p_fr p_nofr j i := by
  dsimp only [friendshipProximity]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    by_cases hctr : i = ctr ∨ j = ctr
    · have hctr' : j = ctr ∨ i = ctr := hctr.symm
      rw [ite_eq_left hctr, ite_eq_left hctr']
    · have hctr' : ¬ (j = ctr ∨ i = ctr) := fun h ↦ hctr h.symm
      rw [ite_eq_right hctr, ite_eq_right hctr']
      rw [not_or] at hctr
      have heq_iff : partner i = j ↔ partner j = i :=
        ⟨fun h ↦ h ▸ h_invol i hctr.1, fun h ↦ h ▸ h_invol j hctr.2⟩
      by_cases hp : partner i = j
      · rw [ite_eq_left hp, ite_eq_left (heq_iff.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt heq_iff.mpr hp)]

/-- Canonical triangle-partner involution on `Fin N` for odd `N` with center `0`. -/
def friendshipPartner {N : ℕ} (hodd : Odd N) (i : Fin N) : Fin N :=
  if i.val = 0 then i
  else if hmod : i.val % 2 = 1 then
    ⟨i.val + 1, by rcases hodd with ⟨k, hk⟩; omega⟩
  else ⟨i.val - 1, by omega⟩

/-- The canonical map `friendshipPartner hodd` is a fixed-point-free involution on
`Fin N \ {⟨0, _⟩}`. -/
theorem friendshipPartner_spec {N : ℕ} (hodd : Odd N) (hN : 1 ≤ N) :
    let ctr : Fin N := ⟨0, by omega⟩
    (∀ i ≠ ctr, friendshipPartner hodd i ≠ ctr) ∧
    (∀ i ≠ ctr, friendshipPartner hodd i ≠ i) ∧
    (∀ i ≠ ctr, friendshipPartner hodd (friendshipPartner hodd i) = i) := by
  dsimp only
  have h0 : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ ↔ i.val ≠ 0 := fun i ↦
    ⟨fun h hv ↦ h (Fin.ext hv), fun hv h ↦ hv (congrArg Fin.val h)⟩
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi0 : i.val ≠ 0 := (h0 i).mp hi
    dsimp only [friendshipPartner]; rw [ite_eq_right hi0, h0]; split_ifs <;> dsimp <;> omega
  · have hi0 : i.val ≠ 0 := (h0 i).mp hi
    dsimp only [friendshipPartner]; rw [ite_eq_right hi0]
    split_ifs <;> (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
  · have hi0 : i.val ≠ 0 := (h0 i).mp hi
    dsimp only [friendshipPartner]; rw [ite_eq_right hi0]
    by_cases hmod : i.val % 2 = 1
    · simp only [hmod, ↓reduceDIte]
      have hne0 : (⟨i.val + 1, by rcases hodd with ⟨k, hk⟩; omega⟩ : Fin N).val ≠ 0 := by
        dsimp; omega
      have hnot : ¬ ((⟨i.val + 1, by rcases hodd with ⟨k, hk⟩; omega⟩ : Fin N).val % 2 = 1) := by
        dsimp; omega
      rw [ite_eq_right hne0]; simp only [hnot, ↓reduceDIte]; ext; dsimp
    · simp only [hmod, ↓reduceDIte]
      have hne0 : (⟨i.val - 1, by omega⟩ : Fin N).val ≠ 0 := by dsimp; omega
      have hmod_pred : (⟨i.val - 1, by omega⟩ : Fin N).val % 2 = 1 := by dsimp; omega
      rw [ite_eq_right hne0]; simp only [hmod_pred, ↓reduceDIte]; ext; dsimp; omega

/-- **Friendship-graph symmetry-breaking equilibrium characterization**: on a complete uniform
migration network (`5 ≤ N`, `0 < m`), a friendship-graph proximity matrix
`friendshipProximity ctr partner p_ctr p_fr p_nofr` is a proximity equilibrium if and only if
`(p_ctr, p_fr, p_nofr)` satisfies the repaired three-dimensional system (with
`h p_nofr * (1 + p_fr - 2 * p_nofr)` in the third equation). -/
theorem isProximityEquilibrium_friendship_iff {N : ℕ} (h5 : 5 ≤ N) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    (h : ℝ → ℝ) (ctr : Fin N) (partner : Fin N → Fin N)
    (h_ctr : ∀ i ≠ ctr, partner i ≠ ctr) (h_self : ∀ i ≠ ctr, partner i ≠ i)
    (h_invol : ∀ i ≠ ctr, partner (partner i) = i) (p_ctr p_fr p_nofr : ℝ) :
    IsProximityEquilibrium μ (uniformMigration N m) h
      (friendshipProximity ctr partner p_ctr p_fr p_nofr) ↔
      (((N : ℝ) - 3) / 2 * h p_ctr * (p_nofr - p_ctr) +
        (h p_ctr / 2) * (2 - 3 * p_ctr + p_fr) - (μ / m) * p_ctr = 0) ∧
      (((N : ℝ) - 3) * h p_nofr * (p_nofr - p_fr) +
        h p_ctr * (p_ctr - p_fr) + h p_fr * (1 - p_fr) - (μ / m) * p_fr = 0) ∧
      (h p_ctr * (p_ctr - p_nofr) +
        h p_nofr * (1 + p_fr - 2 * p_nofr) - (μ / m) * p_nofr = 0) := by
  classical
  let M := uniformMigration N m
  let P := friendshipProximity ctr partner p_ctr p_fr p_nofr
  have hM_ne : ∀ {u v : Fin N}, u ≠ v → M u v = m := fun huv ↦ uniformMigration_of_ne N m huv
  have hP_symm : ∀ a b, P a b = P b a := friendshipProximity_symm h_invol p_ctr p_fr p_nofr
  have hP_diag : ∀ a, P a a = 1 := friendshipProximity_diag ctr partner p_ctr p_fr p_nofr
  have hP_ctr : ∀ {u : Fin N}, u ≠ ctr → P u ctr = p_ctr := fun hu ↦ by
    dsimp only [P, friendshipProximity]; rw [ite_eq_right hu, ite_eq_left (Or.inr rfl)]
  have hP_fr : ∀ {u v : Fin N}, u ≠ ctr → partner u = v → P u v = p_fr := fun {u v} hu hp ↦ by
    have hv : v ≠ ctr := hp ▸ h_ctr u hu
    have huv : u ≠ v := hp ▸ (h_self u hu).symm
    dsimp only [P, friendshipProximity]
    rw [ite_eq_right huv, ite_eq_right (fun h_or ↦ h_or.elim hu hv), ite_eq_left hp]
  have hP_nofr : ∀ {u v : Fin N}, u ≠ v → u ≠ ctr → v ≠ ctr → partner u ≠ v → P u v = p_nofr :=
    fun huv hu hv hnp ↦ by
      dsimp only [P, friendshipProximity]
      rw [ite_eq_right huv, ite_eq_right (fun h_or ↦ h_or.elim hu hv), ite_eq_right hnp]
  have hdrift_ctr : ∀ {j : Fin N}, j ≠ ctr →
      proximityDrift μ M h P ctr j =
        2 * m * (((N : ℝ) - 3) / 2 * h p_ctr * (p_nofr - p_ctr) +
          (h p_ctr / 2) * (2 - 3 * p_ctr + p_fr) - (μ / m) * p_ctr) := by
    intro j hj
    have hPcj : P ctr j = p_ctr := (hP_symm ctr j).trans (hP_ctr hj)
    rw [proximityDrift_eq_sum_erase μ M h hP_diag hP_symm hj.symm, hPcj, hM_ne hj.symm, hM_ne hj]
    let S_base := (Finset.univ.erase ctr).erase j
    let S_rem := S_base.erase (partner j)
    have hpj_mem : partner j ∈ S_base :=
      Finset.mem_erase.mpr ⟨h_self j hj, Finset.mem_erase.mpr ⟨h_ctr j hj, Finset.mem_univ _⟩⟩
    have hcard_rem : S_rem.card = N - 3 := by
      rw [Finset.card_erase_of_mem hpj_mem,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ ctr), Finset.card_univ, Fintype.card_fin]; omega
    rw [← Finset.add_sum_erase S_base _ hpj_mem]
    have hterm_pj : M (partner j) ctr * h (P (partner j) ctr) * (P (partner j) j - p_ctr) +
        M (partner j) j * h (P (partner j) j) * (P (partner j) ctr - p_ctr) =
        m * h p_ctr * (p_fr - p_ctr) := by
      rw [hM_ne (h_ctr j hj), hM_ne (h_self j hj), hP_ctr (h_ctr j hj),
        hP_fr (h_ctr j hj) (h_invol j hj)]; ring
    have hsum_rem : ∑ k ∈ S_rem, (M k ctr * h (P k ctr) * (P k j - p_ctr) +
        M k j * h (P k j) * (P k ctr - p_ctr)) =
        ((N : ℝ) - 3) * (m * h p_ctr * (p_nofr - p_ctr)) := by
      have hconst : ∀ k ∈ S_rem, M k ctr * h (P k ctr) * (P k j - p_ctr) +
          M k j * h (P k j) * (P k ctr - p_ctr) = m * h p_ctr * (p_nofr - p_ctr) := fun k hk ↦ by
        simp only [S_rem, S_base, Finset.mem_erase, Finset.mem_univ, and_true] at hk
        rw [hM_ne hk.2.2, hM_ne hk.2.1, hP_ctr hk.2.2,
          hP_nofr hk.2.1 hk.2.2 hj (fun h_eq ↦ hk.1 (h_eq ▸ (h_invol k hk.2.2).symm))]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_rem, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hterm_pj, hsum_rem]
    have hdiv : 2 * m * ((μ / m) * p_ctr) = 2 * μ * p_ctr := by field_simp [hm.ne']
    linarith [show (m + m) * h p_ctr * (1 - p_ctr) +
      (m * h p_ctr * (p_fr - p_ctr) + ((N : ℝ) - 3) * (m * h p_ctr * (p_nofr - p_ctr))) -
      2 * μ * p_ctr = 2 * m * (((N : ℝ) - 3) / 2 * h p_ctr * (p_nofr - p_ctr) +
        (h p_ctr / 2) * (2 - 3 * p_ctr + p_fr)) - 2 * μ * p_ctr by ring]
  have hdrift_fr : ∀ {i j : Fin N}, i ≠ ctr → partner i = j →
      proximityDrift μ M h P i j =
        2 * m * (((N : ℝ) - 3) * h p_nofr * (p_nofr - p_fr) +
          h p_ctr * (p_ctr - p_fr) + h p_fr * (1 - p_fr) - (μ / m) * p_fr) := by
    intro i j hi hp
    have hj : j ≠ ctr := hp ▸ h_ctr i hi
    have hij : i ≠ j := hp ▸ (h_self i hi).symm
    rw [proximityDrift_eq_sum_erase μ M h hP_diag hP_symm hij, hP_fr hi hp, hM_ne hij,
      hM_ne hij.symm]
    let S_base := (Finset.univ.erase i).erase j
    let S_rem := S_base.erase ctr
    have hctr_mem : ctr ∈ S_base :=
      Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ ctr⟩⟩
    have hcard_rem : S_rem.card = N - 3 := by
      rw [Finset.card_erase_of_mem hctr_mem,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    rw [← Finset.add_sum_erase S_base _ hctr_mem]
    have hterm_ctr : M ctr i * h (P ctr i) * (P ctr j - p_fr) +
        M ctr j * h (P ctr j) * (P ctr i - p_fr) = 2 * m * h p_ctr * (p_ctr - p_fr) := by
      rw [hM_ne hi.symm, hM_ne hj.symm, (hP_symm ctr i).trans (hP_ctr hi),
        (hP_symm ctr j).trans (hP_ctr hj)]; ring
    have hsum_rem : ∑ k ∈ S_rem, (M k i * h (P k i) * (P k j - p_fr) +
        M k j * h (P k j) * (P k i - p_fr)) =
        ((N : ℝ) - 3) * (2 * m * h p_nofr * (p_nofr - p_fr)) := by
      have hconst : ∀ k ∈ S_rem, M k i * h (P k i) * (P k j - p_fr) +
          M k j * h (P k j) * (P k i - p_fr) = 2 * m * h p_nofr * (p_nofr - p_fr) := fun k hk ↦ by
        simp only [S_rem, S_base, Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have hpki : partner k ≠ i := fun h_eq ↦
          hk.2.1 ((h_invol k hk.1).symm.trans ((congrArg partner h_eq).trans hp))
        have hpkj : partner k ≠ j := fun h_eq ↦
          hk.2.2 ((h_invol k hk.1).symm.trans ((congrArg partner h_eq).trans (hp ▸ h_invol i hi)))
        rw [hM_ne hk.2.2, hM_ne hk.2.1, hP_nofr hk.2.2 hk.1 hi hpki,
          hP_nofr hk.2.1 hk.1 hj hpkj]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_rem, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hterm_ctr, hsum_rem]
    have hdiv : 2 * m * ((μ / m) * p_fr) = 2 * μ * p_fr := by field_simp [hm.ne']
    linarith [show (m + m) * h p_fr * (1 - p_fr) +
      (2 * m * h p_ctr * (p_ctr - p_fr) + ((N : ℝ) - 3) * (2 * m * h p_nofr * (p_nofr - p_fr))) -
      2 * μ * p_fr = 2 * m * (((N : ℝ) - 3) * h p_nofr * (p_nofr - p_fr) +
        h p_ctr * (p_ctr - p_fr) + h p_fr * (1 - p_fr)) - 2 * μ * p_fr by ring]
  have hdrift_nofr : ∀ {i j : Fin N}, i ≠ j → i ≠ ctr → j ≠ ctr → partner i ≠ j →
      proximityDrift μ M h P i j =
        2 * m * (h p_ctr * (p_ctr - p_nofr) +
          h p_nofr * (1 + p_fr - 2 * p_nofr) - (μ / m) * p_nofr) := by
    intro i j hij hi hj hnp
    rw [proximityDrift_eq_sum_erase μ M h hP_diag hP_symm hij, hP_nofr hij hi hj hnp, hM_ne hij,
      hM_ne hij.symm]
    let S₀ := (Finset.univ.erase i).erase j
    let S₁ := S₀.erase ctr
    let S₂ := S₁.erase (partner i)
    let S₃ := S₂.erase (partner j)
    have hctr_mem : ctr ∈ S₀ :=
      Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ ctr⟩⟩
    have hpi_mem : partner i ∈ S₁ := Finset.mem_erase.mpr
      ⟨h_ctr i hi, Finset.mem_erase.mpr ⟨hnp, Finset.mem_erase.mpr
        ⟨h_self i hi, Finset.mem_univ _⟩⟩⟩
    have hnpj : partner j ≠ i := fun h_eq ↦ hnp (h_eq ▸ h_invol j hj)
    have hpj_ne_pi : partner j ≠ partner i := fun h_eq ↦ hij.symm
      ((h_invol j hj).symm.trans (h_eq ▸ h_invol i hi))
    have hpj_mem : partner j ∈ S₂ := Finset.mem_erase.mpr
      ⟨hpj_ne_pi, Finset.mem_erase.mpr ⟨h_ctr j hj, Finset.mem_erase.mpr
        ⟨h_self j hj, Finset.mem_erase.mpr ⟨hnpj, Finset.mem_univ _⟩⟩⟩⟩
    rw [← Finset.add_sum_erase S₀ _ hctr_mem, ← Finset.add_sum_erase S₁ _ hpi_mem,
      ← Finset.add_sum_erase S₂ _ hpj_mem]
    have hterm_ctr : M ctr i * h (P ctr i) * (P ctr j - p_nofr) +
        M ctr j * h (P ctr j) * (P ctr i - p_nofr) = 2 * m * h p_ctr * (p_ctr - p_nofr) := by
      rw [hM_ne hi.symm, hM_ne hj.symm, (hP_symm ctr i).trans (hP_ctr hi),
        (hP_symm ctr j).trans (hP_ctr hj)]; ring
    have hterm_pi : M (partner i) i * h (P (partner i) i) * (P (partner i) j - p_nofr) +
        M (partner i) j * h (P (partner i) j) * (P (partner i) i - p_nofr) =
        m * h p_nofr * (p_fr - p_nofr) := by
      rw [hM_ne (h_self i hi), hM_ne hnp, hP_fr (h_ctr i hi) (h_invol i hi),
        hP_nofr hnp (h_ctr i hi) hj (fun h_eq ↦ hij ((h_invol i hi).symm.trans h_eq))]; ring
    have hterm_pj : M (partner j) i * h (P (partner j) i) * (P (partner j) j - p_nofr) +
        M (partner j) j * h (P (partner j) j) * (P (partner j) i - p_nofr) =
        m * h p_nofr * (p_fr - p_nofr) := by
      rw [hM_ne hnpj, hM_ne (h_self j hj),
        hP_nofr hnpj (h_ctr j hj) hi (fun h_eq ↦ hij.symm ((h_invol j hj).symm.trans h_eq)),
        hP_fr (h_ctr j hj) (h_invol j hj)]; ring
    have hsum_rem : ∑ k ∈ S₃, (M k i * h (P k i) * (P k j - p_nofr) +
        M k j * h (P k j) * (P k i - p_nofr)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      simp only [S₃, S₂, S₁, S₀, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [hP_nofr hk.2.2.2.2 hk.2.2.1 hi (fun h_eq ↦ hk.2.1 (h_eq ▸ (h_invol k hk.2.2.1).symm)),
        hP_nofr hk.2.2.2.1 hk.2.2.1 hj (fun h_eq ↦ hk.1 (h_eq ▸ (h_invol k hk.2.2.1).symm))]; ring
    rw [hterm_ctr, hterm_pi, hterm_pj, hsum_rem, add_zero]
    have hdiv : 2 * m * ((μ / m) * p_nofr) = 2 * μ * p_nofr := by field_simp [hm.ne']
    linarith [show (m + m) * h p_nofr * (1 - p_nofr) + (2 * m * h p_ctr * (p_ctr - p_nofr) +
        (m * h p_nofr * (p_fr - p_nofr) + m * h p_nofr * (p_fr - p_nofr))) - 2 * μ * p_nofr =
      2 * m * (h p_ctr * (p_ctr - p_nofr) + h p_nofr * (1 + p_fr - 2 * p_nofr)) -
        2 * μ * p_nofr by ring]
  have hpos : 0 < (Finset.univ.erase ctr).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ctr), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j₀, hj₀_mem⟩ := Finset.card_pos.mp hpos
  have hj₀ : j₀ ≠ ctr := (Finset.mem_erase.mp hj₀_mem).1
  refine ⟨fun hP ↦ ⟨?_, ?_, ?_⟩, fun ⟨heq1, heq2, heq3⟩ ↦ ⟨hP_diag, hP_symm, fun i j hij ↦ ?_⟩⟩
  · have hd := hP.2.2 ctr j₀ hj₀.symm; rw [hdrift_ctr hj₀] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  · have hd := hP.2.2 j₀ (partner j₀) (h_self j₀ hj₀).symm; rw [hdrift_fr hj₀ rfl] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  · let S_rem := ((Finset.univ.erase ctr).erase j₀).erase (partner j₀)
    have hpj_mem : partner j₀ ∈ (Finset.univ.erase ctr).erase j₀ :=
      Finset.mem_erase.mpr ⟨h_self j₀ hj₀, Finset.mem_erase.mpr ⟨h_ctr j₀ hj₀, Finset.mem_univ _⟩⟩
    have hpos3 : 0 < S_rem.card := by
      rw [Finset.card_erase_of_mem hpj_mem,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩),
        Finset.card_erase_of_mem (Finset.mem_univ ctr), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨l₀, hl₀_mem⟩ := Finset.card_pos.mp hpos3
    simp only [S_rem, Finset.mem_erase, Finset.mem_univ, and_true] at hl₀_mem
    have hd := hP.2.2 j₀ l₀ hl₀_mem.2.1.symm
    rw [hdrift_nofr hl₀_mem.2.1.symm hj₀ hl₀_mem.2.2 hl₀_mem.1.symm] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  · by_cases hi : i = ctr
    · subst hi; rw [hdrift_ctr hij.symm, heq1, mul_zero]
    · by_cases hj : j = ctr
      · subst hj; rw [proximityDrift_symm μ M h hP_symm, hdrift_ctr hij, heq1, mul_zero]
      · by_cases hp : partner i = j
        · rw [hdrift_fr hi hp, heq2, mul_zero]
        · rw [hdrift_nofr hij hi hj hp, heq3, mul_zero]

/-- At any positive uniform equilibrium `0 < p` with `0 < h p` and
`h p * (1 - p) - (μ / m) * p = 0`, the unadjusted third friendship-graph expression
`h p * (p - p) + h p * (1 - p + 2 * p) - (μ / m) * p` fails with residual `2 * h p * p > 0`,
whereas `h p * (p - p) + h p * (1 + p - 2 * p) - (μ / m) * p = 0` holds. -/
theorem erratum5_friendship_printed_eq_ne_zero {μ m p : ℝ} {h : ℝ → ℝ} (hp : 0 < p) (hhp : 0 < h p)
    (hroot : h p * (1 - p) - (μ / m) * p = 0) :
    h p * (p - p) + h p * (1 - p + 2 * p) - (μ / m) * p ≠ 0 ∧
      h p * (p - p) + h p * (1 + p - 2 * p) - (μ / m) * p = 0 := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 2 * h p * p := by positivity
    linarith [show h p * (p - p) + h p * (1 - p + 2 * p) - (μ / m) * p =
      (h p * (1 - p) - (μ / m) * p) + 2 * h p * p by ring]
  · linarith [show h p * (p - p) + h p * (1 + p - 2 * p) - (μ / m) * p =
      h p * (1 - p) - (μ / m) * p by ring]

/-- On `N = 5` with `h(x) = x ^ 2`, `μ = 1 / 4`, `m = 1`, and
`(p_ctr, p_fr, p_nofr) = (1 / 2, 1 / 2, 1 / 2)`, `friendshipProximity` is a genuine proximity
equilibrium satisfying all three friendship-graph equilibrium equations, whereas the expression
with `1 - p + 2 * p` evaluates to `1 / 4 ≠ 0`. -/
theorem erratum5_friendship_counterexample_finFive :
    let hodd : Odd 5 := ⟨2, rfl⟩
    let ctr : Fin 5 := ⟨0, by decide⟩
    let partner := friendshipPartner hodd
    let h : ℝ → ℝ := fun x ↦ x ^ 2
    let μ : ℝ := 1 / 4
    let m : ℝ := 1
    let p : ℝ := 1 / 2
    IsProximityEquilibrium μ (uniformMigration 5 m) h (friendshipProximity ctr partner p p p) ∧
      (((5 : ℝ) - 3) / 2 * h p * (p - p) + (h p / 2) * (2 - 3 * p + p) - (μ / m) * p = 0) ∧
      (((5 : ℝ) - 3) * h p * (p - p) + h p * (p - p) + h p * (1 - p) - (μ / m) * p = 0) ∧
      (h p * (p - p) + h p * (1 + p - 2 * p) - (μ / m) * p = 0) ∧
      (h p * (p - p) + h p * (1 - p + 2 * p) - (μ / m) * p ≠ 0) := by
  dsimp only
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hspec := friendshipPartner_spec hodd (by decide : 1 ≤ 5)
  have hroot : (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) - ((1 / 4 : ℝ) / 1) * (1 / 2) = 0 := by norm_num
  have hiff := (isProximityEquilibrium_friendship_iff (by decide : 5 ≤ 5) (1 / 4)
    (by norm_num : (0 : ℝ) < 1) (fun x ↦ x ^ 2) ⟨0, by decide⟩ (friendshipPartner hodd)
    hspec.1 hspec.2.1 hspec.2.2 (1 / 2) (1 / 2) (1 / 2)).mpr
  have heq1 : ((5 : ℝ) - 3) / 2 * (1 / 2 : ℝ) ^ 2 * (1 / 2 - 1 / 2) +
      ((1 / 2 : ℝ) ^ 2 / 2) * (2 - 3 * (1 / 2) + 1 / 2) - ((1 / 4 : ℝ) / 1) * (1 / 2) = 0 := by
    norm_num
  have heq2 : ((5 : ℝ) - 3) * (1 / 2 : ℝ) ^ 2 * (1 / 2 - 1 / 2) +
      (1 / 2 : ℝ) ^ 2 * (1 / 2 - 1 / 2) + (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) -
      ((1 / 4 : ℝ) / 1) * (1 / 2) = 0 := by
    norm_num
  have h3 := erratum5_friendship_printed_eq_ne_zero (h := fun x ↦ x ^ 2) (by norm_num)
    (by norm_num) hroot
  exact ⟨hiff ⟨heq1, heq2, h3.2⟩, heq1, heq2, h3.2, h3.1⟩

/-- **Large-population inter-cluster flux bound for cluster `S`**: when `S.card < N`, `0 < μ`,
`0 < m`, `p₁ ∈ [0, 1]`, and `0 ≤ h p₁ ≤ M_h`, the first two-cluster equilibrium equation implies
`|h p_inter * (p_inter - p₁)| ≤ (μ / m + M_h) / (N - S.card)`. -/
theorem twoCluster_inter_bound_left {N : ℕ} {μ m M_h p₁ p_inter : ℝ} {h : ℝ → ℝ}
    {S : Finset (Fin N)} (hS : S.card < N) (hμ : 0 < μ) (hm : 0 < m)
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hh₁ : 0 ≤ h p₁ ∧ h p₁ ≤ M_h)
    (heq1 : (N - S.card : ℝ) * h p_inter * (p_inter - p₁) + h p₁ * (1 - p₁) - (μ / m) * p₁ = 0) :
    |h p_inter * (p_inter - p₁)| ≤ (μ / m + M_h) / (N - S.card : ℝ) := by
  have hNK : (0 : ℝ) < (N : ℝ) - (S.card : ℝ) := by
    have hlt : (S.card : ℝ) < (N : ℝ) := by exact_mod_cast hS
    linarith
  rw [le_div_iff₀ hNK, mul_comm]
  have hid : ((N : ℝ) - (S.card : ℝ)) * (h p_inter * (p_inter - p₁)) =
      (μ / m) * p₁ - h p₁ * (1 - p₁) := by linarith
  rw [← abs_of_pos hNK, ← abs_mul, hid]
  have h1 : |(μ / m) * p₁| ≤ μ / m := by
    rw [abs_of_nonneg (mul_nonneg (div_pos hμ hm).le hp₁.1)]
    nlinarith [div_pos hμ hm, hp₁.2]
  have h2 : |h p₁ * (1 - p₁)| ≤ M_h := by
    rw [abs_of_nonneg (mul_nonneg hh₁.1 (sub_nonneg.mpr hp₁.2))]
    nlinarith [hh₁.1, hh₁.2, hp₁.1, hp₁.2]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Large-population inter-cluster flux bound for cluster `Sᶜ`**: when `0 < S.card`, `0 < μ`,
`0 < m`, `p₂ ∈ [0, 1]`, and `0 ≤ h p₂ ≤ M_h`, the second two-cluster equilibrium equation implies
`|h p_inter * (p_inter - p₂)| ≤ (μ / m + M_h) / S.card`. -/
theorem twoCluster_inter_bound_right {N : ℕ} {μ m M_h p₂ p_inter : ℝ} {h : ℝ → ℝ}
    {S : Finset (Fin N)} (hS : 0 < S.card) (hμ : 0 < μ) (hm : 0 < m)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hh₂ : 0 ≤ h p₂ ∧ h p₂ ≤ M_h)
    (heq2 : (S.card : ℝ) * h p_inter * (p_inter - p₂) + h p₂ * (1 - p₂) - (μ / m) * p₂ = 0) :
    |h p_inter * (p_inter - p₂)| ≤ (μ / m + M_h) / (S.card : ℝ) := by
  have hK : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  rw [le_div_iff₀ hK, mul_comm]
  have hid : (S.card : ℝ) * (h p_inter * (p_inter - p₂)) =
      (μ / m) * p₂ - h p₂ * (1 - p₂) := by linarith
  rw [← abs_of_pos hK, ← abs_mul, hid]
  have h1 : |(μ / m) * p₂| ≤ μ / m := by
    rw [abs_of_nonneg (mul_nonneg (div_pos hμ hm).le hp₂.1)]
    nlinarith [div_pos hμ hm, hp₂.2]
  have h2 : |h p₂ * (1 - p₂)| ≤ M_h := by
    rw [abs_of_nonneg (mul_nonneg hh₂.1 (sub_nonneg.mpr hp₂.2))]
    nlinarith [hh₂.1, hh₂.2, hp₂.1, hp₂.2]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Large-population non-friend flux decay for friendship equilibria**: when `3 < N`, `0 < μ`,
`0 < m`, `p_ctr, p_fr ∈ [0, 1]`, and `0 ≤ h x ≤ M_h` on `[0, 1]`, the outer-partner equilibrium
equation implies `|h p_nofr * (p_nofr - p_fr)| ≤ (μ / m + 2 * M_h) / (N - 3)`. -/
theorem friendship_inter_bound {N : ℕ} {μ m M_h p_ctr p_fr p_nofr : ℝ} {h : ℝ → ℝ}
    (hN : 3 < N) (hμ : 0 < μ) (hm : 0 < m)
    (hp_ctr : p_ctr ∈ Set.Icc (0 : ℝ) 1) (hp_fr : p_fr ∈ Set.Icc (0 : ℝ) 1)
    (hh_ctr : 0 ≤ h p_ctr ∧ h p_ctr ≤ M_h) (hh_fr : 0 ≤ h p_fr ∧ h p_fr ≤ M_h)
    (heq2 : ((N : ℝ) - 3) * h p_nofr * (p_nofr - p_fr) +
      h p_ctr * (p_ctr - p_fr) + h p_fr * (1 - p_fr) - (μ / m) * p_fr = 0) :
    |h p_nofr * (p_nofr - p_fr)| ≤ (μ / m + 2 * M_h) / ((N : ℝ) - 3) := by
  have hN3 : (0 : ℝ) < (N : ℝ) - 3 := by
    have hlt : (3 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [le_div_iff₀ hN3, mul_comm]
  have hid : ((N : ℝ) - 3) * (h p_nofr * (p_nofr - p_fr)) =
      (μ / m) * p_fr - h p_ctr * (p_ctr - p_fr) - h p_fr * (1 - p_fr) := by linarith
  rw [← abs_of_pos hN3, ← abs_mul, hid]
  have h1 : |(μ / m) * p_fr| ≤ μ / m := by
    rw [abs_of_nonneg (mul_nonneg (div_pos hμ hm).le hp_fr.1)]
    nlinarith [div_pos hμ hm, hp_fr.2]
  have h2 : |h p_ctr * (p_ctr - p_fr)| ≤ M_h := by
    rw [abs_mul, abs_of_nonneg hh_ctr.1]
    have habs_diff : |p_ctr - p_fr| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hp_ctr.2, hp_fr.1], by linarith [hp_fr.2, hp_ctr.1]⟩
    exact (mul_le_mul hh_ctr.2 habs_diff (abs_nonneg _) (hh_ctr.1.trans hh_ctr.2)).trans_eq
      (mul_one M_h)
  have h3 : |h p_fr * (1 - p_fr)| ≤ M_h := by
    rw [abs_of_nonneg (mul_nonneg hh_fr.1 (sub_nonneg.mpr hp_fr.2))]
    nlinarith [hh_fr.1, hh_fr.2, hp_fr.1, hp_fr.2]
  have htri : |(μ / m) * p_fr - h p_ctr * (p_ctr - p_fr) - h p_fr * (1 - p_fr)| ≤
      |(μ / m) * p_fr| + |h p_ctr * (p_ctr - p_fr)| + |h p_fr * (1 - p_fr)| := by
    calc |(μ / m) * p_fr - h p_ctr * (p_ctr - p_fr) - h p_fr * (1 - p_fr)|
        ≤ |(μ / m) * p_fr - h p_ctr * (p_ctr - p_fr)| + |h p_fr * (1 - p_fr)| := abs_sub _ _
      _ ≤ (|(μ / m) * p_fr| + |h p_ctr * (p_ctr - p_fr)|) + |h p_fr * (1 - p_fr)| :=
          add_le_add_left (abs_sub _ _) _
  linarith

/-- **Finite-`N` collapse of intransitive friendship equilibria**: for any bounded feedback
function (`0 ≤ h x ≤ M_h` on `[0, 1]`) vanishing below threshold `c > 0` (`h x = 0` for `x < c`),
any connected intransitive friendship equilibrium (`0 < h p_ctr` and `h p_nofr = 0`) can exist
only for bounded population size
`N ≤ 3 + 9 * M_h * (M_h + μ / m) / (2 * (μ / m) ^ 2 * c ^ 2)`. -/
theorem friendship_card_le_of_intransitive {N : ℕ} {μ m c M_h p_ctr p_fr p_nofr : ℝ}
    {h : ℝ → ℝ} (h5 : 5 ≤ N) (hμ : 0 < μ) (hm : 0 < m) (hc : 0 < c)
    (hh_below : ∀ x < c, h x = 0)
    (hh_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ M_h)
    (hp_ctr : p_ctr ∈ Set.Icc (0 : ℝ) 1) (hp_fr : p_fr ∈ Set.Icc (0 : ℝ) 1)
    (hp_nofr : p_nofr ∈ Set.Icc (0 : ℝ) 1)
    (h_conn : 0 < h p_ctr) (h_intrans : h p_nofr = 0)
    (heq1 : ((N : ℝ) - 3) / 2 * h p_ctr * (p_nofr - p_ctr) +
      (h p_ctr / 2) * (2 - 3 * p_ctr + p_fr) - (μ / m) * p_ctr = 0)
    (heq3 : h p_ctr * (p_ctr - p_nofr) +
      h p_nofr * (1 + p_fr - 2 * p_nofr) - (μ / m) * p_nofr = 0) :
    (N : ℝ) ≤ 3 + 9 * M_h * (M_h + μ / m) / (2 * (μ / m) ^ 2 * c ^ 2) := by
  have hp_ctr_ge_c : c ≤ p_ctr := by
    by_contra hlt; linarith [hh_below p_ctr (not_le.mp hlt)]
  have hh_ctr := hh_bdd p_ctr hp_ctr
  have hratio_pos : 0 < μ / m := div_pos hμ hm
  have hM_pos : 0 < M_h := h_conn.trans_le hh_ctr.2
  have h_rel : h p_ctr * (p_ctr - p_nofr) = (μ / m) * p_nofr := by
    rw [h_intrans, zero_mul, add_zero, sub_eq_zero] at heq3; exact heq3
  have hp_nofr_le : p_nofr ≤ p_ctr := by
    have hprod_nonneg : 0 ≤ h p_ctr * (p_ctr - p_nofr) :=
      h_rel.symm ▸ mul_nonneg hratio_pos.le hp_nofr.1
    nlinarith
  have hN3_nonneg : (0 : ℝ) ≤ (N : ℝ) - 3 := by
    have h5_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h5
    linarith
  have hh_ctr_lb : (2 / 3) * (μ / m) * c ≤ h p_ctr := by
    have hfirst_nonpos : ((N : ℝ) - 3) / 2 * h p_ctr * (p_nofr - p_ctr) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (div_nonneg hN3_nonneg zero_le_two) h_conn.le) (sub_nonpos.mpr hp_nofr_le)
    have hsecond_le : (h p_ctr / 2) * (2 - 3 * p_ctr + p_fr) ≤ (3 / 2) * h p_ctr := by
      have hlin : 2 - 3 * p_ctr + p_fr ≤ 3 := by linarith [hp_ctr.1, hp_fr.2]
      nlinarith [h_conn.le]
    linarith [mul_le_mul_of_nonneg_left hp_ctr_ge_c hratio_pos.le]
  have h_pnofr_lb : (2 / 3) * (μ / m) * c ^ 2 ≤ p_nofr * (M_h + μ / m) := by
    have h1 : p_nofr * (h p_ctr + μ / m) = h p_ctr * p_ctr := by linarith
    have h2 : ((2 / 3) * (μ / m) * c) * c ≤ h p_ctr * p_ctr :=
      mul_le_mul hh_ctr_lb hp_ctr_ge_c hc.le (by positivity)
    have h3 : p_nofr * (h p_ctr + μ / m) ≤ p_nofr * (M_h + μ / m) :=
      mul_le_mul_of_nonneg_left (by linarith [hh_ctr.2]) hp_nofr.1
    nlinarith
  have h_ub : ((N : ℝ) - 3) * (μ / m) * p_nofr ≤ 3 * M_h := by
    have hid : ((N : ℝ) - 3) * (μ / m) * p_nofr =
        h p_ctr * (2 - 3 * p_ctr + p_fr) - 2 * (μ / m) * p_ctr := by
      have hmul : ((N : ℝ) - 3) * (h p_ctr * (p_nofr - p_ctr)) +
          h p_ctr * (2 - 3 * p_ctr + p_fr) - 2 * (μ / m) * p_ctr = 0 := by linarith
      rw [show h p_ctr * (p_nofr - p_ctr) = - ((μ / m) * p_nofr) by linarith] at hmul; linarith
    have ha : h p_ctr * (2 - 3 * p_ctr + p_fr) ≤ h p_ctr * 3 :=
      mul_le_mul_of_nonneg_left (by linarith [hp_ctr.1, hp_fr.2]) h_conn.le
    have hterm2 : 0 ≤ 2 * (μ / m) * p_ctr :=
      mul_nonneg (mul_nonneg zero_le_two hratio_pos.le) hp_ctr.1
    nlinarith [hh_ctr.2]
  have hprod : ((N : ℝ) - 3) * (2 * (μ / m) ^ 2 * c ^ 2) ≤ 9 * M_h * (M_h + μ / m) := by
    calc ((N : ℝ) - 3) * (2 * (μ / m) ^ 2 * c ^ 2)
        = 3 * ((N : ℝ) - 3) * (μ / m) * ((2 / 3) * (μ / m) * c ^ 2) := by ring
      _ ≤ 3 * ((N : ℝ) - 3) * (μ / m) * (p_nofr * (M_h + μ / m)) :=
          mul_le_mul_of_nonneg_left h_pnofr_lb
            (mul_nonneg (mul_nonneg (by norm_num) hN3_nonneg) hratio_pos.le)
      _ = 3 * (((N : ℝ) - 3) * (μ / m) * p_nofr) * (M_h + μ / m) := by ring
      _ ≤ 3 * (3 * M_h) * (M_h + μ / m) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 9 * M_h * (M_h + μ / m) := by ring
  have hden_pos : 0 < 2 * (μ / m) ^ 2 * c ^ 2 := by positivity
  linarith [(le_div_iff₀ hden_pos).mpr hprod]

/-- **Continuous-feedback joint satisfiability of intransitive friendship equilibria on `Fin 5`**:
there exists a globally continuous, nondecreasing threshold feedback function `h : ℝ → ℝ` with
`h 0 = 0`, `h 1 = 1`, and `h x = 0` for `x < 7 / 12`, together with parameters `μ = 1 / 20`,
`m = 1`, and `(p_ctr, p_fr, p_nofr) = (2 / 3, 7 / 9, 1 / 2)` on `N = 5`, satisfying
`IsProximityEquilibrium` and every hypothesis of `friendship_card_le_of_intransitive`
(`0 < h p_ctr` and `h p_nofr = 0`). -/
theorem exists_continuous_intransitive_friendship_finFive :
    ∃ (h : ℝ → ℝ) (μ m c M_h p_ctr p_fr p_nofr : ℝ),
      let hodd : Odd 5 := ⟨2, rfl⟩
      Continuous h ∧ Monotone h ∧ h 0 = 0 ∧ h 1 = 1 ∧
      0 < μ ∧ 0 < m ∧ 0 < c ∧
      (∀ x < c, h x = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ M_h) ∧
      p_ctr ∈ Set.Icc (0 : ℝ) 1 ∧ p_fr ∈ Set.Icc (0 : ℝ) 1 ∧ p_nofr ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < h p_ctr ∧ h p_nofr = 0 ∧
      IsProximityEquilibrium μ (uniformMigration 5 m) h
        (friendshipProximity ⟨0, by decide⟩ (friendshipPartner hodd) p_ctr p_fr p_nofr) := by
  let l1 : ℝ → ℝ := fun x ↦ (9 / 5) * (x - 7 / 12)
  let l2 : ℝ → ℝ := fun x ↦ 3 / 20 + (9 / 10) * (x - 2 / 3)
  let l3 : ℝ → ℝ := fun x ↦ 1 / 4 + (27 / 8) * (x - 7 / 9)
  let h : ℝ → ℝ := fun x ↦ min 1 (max 0 (max (min (l1 x) (l2 x)) (l3 x)))
  refine ⟨h, 1 / 20, 1, 7 / 12, 1, 2 / 3, 7 / 9, 1 / 2, ?_⟩
  dsimp only
  have hcont : Continuous h := by dsimp only [h, l1, l2, l3]; fun_prop
  have hmono : Monotone h := by
    have hm1 : Monotone l1 := fun a b hab ↦ by dsimp only [l1]; linarith
    have hm2 : Monotone l2 := fun a b hab ↦ by dsimp only [l2]; linarith
    have hm3 : Monotone l3 := fun a b hab ↦ by dsimp only [l3]; linarith
    exact monotone_const.min (monotone_const.max ((hm1.min hm2).max hm3))
  have hh_below : ∀ x < (7 / 12 : ℝ), h x = 0 := fun x hx ↦ by
    have h1 : min (l1 x) (l2 x) ≤ 0 := min_le_of_left_le (by dsimp only [l1]; linarith)
    have h3 : l3 x ≤ 0 := by dsimp only [l3]; linarith
    dsimp only [h]; rw [max_eq_left (max_le h1 h3), min_eq_right zero_le_one]
  have hh_ctr : h (2 / 3) = 3 / 20 := by dsimp only [h, l1, l2, l3]; norm_num
  have hh_fr : h (7 / 9) = 1 / 4 := by dsimp only [h, l1, l2, l3]; norm_num
  have hh_nofr : h (1 / 2) = 0 := hh_below (1 / 2) (by norm_num)
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hspec := friendshipPartner_spec hodd (by decide : 1 ≤ 5)
  have heq : IsProximityEquilibrium (1 / 20) (uniformMigration 5 1) h
      (friendshipProximity ⟨0, by decide⟩ (friendshipPartner hodd) (2 / 3) (7 / 9) (1 / 2)) := by
    rw [isProximityEquilibrium_friendship_iff (by decide : 5 ≤ 5) (1 / 20)
      (by norm_num : (0 : ℝ) < 1) h ⟨0, by decide⟩ (friendshipPartner hodd)
      hspec.1 hspec.2.1 hspec.2.2 (2 / 3) (7 / 9) (1 / 2), hh_ctr, hh_fr, hh_nofr]
    norm_num
  exact ⟨hcont, hmono, hh_below 0 (by norm_num), by dsimp only [h, l1, l2, l3]; norm_num,
    by norm_num, by norm_num, by norm_num, hh_below,
    fun _ _ ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by rw [hh_ctr]; norm_num, hh_nofr, heq⟩

/-! ### 7. Temporary Geographic Isolation and Large-Metapopulation Homogenization -/

/-- Migration matrix during temporary geographic isolation between `S` and `Sᶜ`: off-diagonal
migration equals `m` within `S` and within `Sᶜ`, and `0` between `S` and `Sᶜ` and on the
diagonal. -/
def isolatedClusterMigration (N : ℕ) (m : ℝ) (S : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i ≠ j ∧ (i ∈ S ↔ j ∈ S) then m else 0

/-- Definitional expansion of `isolatedClusterMigration`. -/
theorem isolatedClusterMigration_def (N : ℕ) (m : ℝ) (S : Finset (Fin N)) (i j : Fin N) :
    isolatedClusterMigration N m S i j = if i ≠ j ∧ (i ∈ S ↔ j ∈ S) then m else 0 := rfl

/-- Diagonal entries of `isolatedClusterMigration` equal `0`. -/
@[simp, grind =]
theorem isolatedClusterMigration_diag (N : ℕ) (m : ℝ) (S : Finset (Fin N)) (i : Fin N) :
    isolatedClusterMigration N m S i i = 0 := by
  simp [isolatedClusterMigration_def]

private lemma twoClusterProximity_eq_of_iff {N : ℕ} (S : Finset (Fin N)) (p q : ℝ)
    {u v : Fin N} (huv : u ≠ v) (hs : u ∈ S ↔ v ∈ S) :
    twoClusterProximity (S : Set (Fin N)) p p q u v = p := by
  by_cases hu : u ∈ S
  · exact twoClusterProximity_of_mem (S : Set (Fin N)) p p q huv hu (hs.mp hu)
  · exact twoClusterProximity_of_not_mem (S : Set (Fin N)) p p q huv hu (fun hv ↦ hu (hs.mpr hv))

private lemma twoClusterProximity_eq_of_not_iff {N : ℕ} (S : Finset (Fin N)) (p q : ℝ)
    {u v : Fin N} (hns : ¬ (u ∈ S ↔ v ∈ S)) :
    twoClusterProximity (S : Set (Fin N)) p p q u v = q := by
  by_cases hu : u ∈ S
  · exact twoClusterProximity_of_mem_not_mem (S : Set (Fin N)) p p q hu
      (fun hv ↦ hns ⟨fun _ ↦ hv, fun _ ↦ hu⟩)
  · have hv : v ∈ S := by
      by_contra hv; exact hns ⟨fun h ↦ absurd h hu, fun h ↦ absurd h hv⟩
    rw [twoClusterProximity_symm]
    exact twoClusterProximity_of_mem_not_mem (S : Set (Fin N)) p p q hv hu

/-- **Exact two-cluster ODE trajectory during temporary geographic isolation**: if `p_eq` satisfies
the uniform equilibrium relation `h p_eq * (1 - p_eq) = (μ / m) * p_eq` (`m ≠ 0`), then under
`isolatedClusterMigration N m S` intra-cluster proximities remain constant at `p_eq` while
inter-cluster proximities decay exponentially as `p_eq * Real.exp (-2 * μ * t)`. -/
theorem hasDerivAt_twoClusterProximity_isolation {N : ℕ} (μ : ℝ) {m : ℝ} (hm : m ≠ 0)
    (h : ℝ → ℝ) (S : Finset (Fin N)) {p_eq : ℝ}
    (hroot : h p_eq * (1 - p_eq) = (μ / m) * p_eq) (t : ℝ) (i j : Fin N) :
    HasDerivAt
      (fun u ↦ twoClusterProximity (S : Set (Fin N)) p_eq p_eq
        (p_eq * Real.exp (-2 * μ * u)) i j)
      (proximityDrift μ (isolatedClusterMigration N m S) h
        (twoClusterProximity (S : Set (Fin N)) p_eq p_eq
          (p_eq * Real.exp (-2 * μ * t))) i j) t := by
  let S_set : Set (Fin N) := (S : Set (Fin N))
  let M := isolatedClusterMigration N m S
  let q : ℝ → ℝ := fun u ↦ p_eq * Real.exp (-2 * μ * u)
  by_cases hij : i = j
  · subst hij
    simpa [twoClusterProximity_diag, proximityDrift_diag] using hasDerivAt_const t (1 : ℝ)
  · by_cases hsame : (i ∈ S ↔ j ∈ S)
    · have hfun : (fun u ↦ twoClusterProximity S_set p_eq p_eq (q u) i j) = fun _ ↦ p_eq :=
        funext fun u ↦ twoClusterProximity_eq_of_iff S p_eq (q u) hij hsame
      have hdrift0 : proximityDrift μ M h (twoClusterProximity S_set p_eq p_eq (q t)) i j = 0 := by
        rw [proximityDrift_eq_sum_erase μ M h (twoClusterProximity_diag S_set p_eq p_eq (q t))
          (twoClusterProximity_symm S_set p_eq p_eq (q t)) hij,
          twoClusterProximity_eq_of_iff S p_eq (q t) hij hsame]
        have hMij : M i j = m := ite_eq_left ⟨hij, hsame⟩
        have hMji : M j i = m := ite_eq_left ⟨Ne.symm hij, hsame.symm⟩
        have hsum0 : ∑ k ∈ (Finset.univ.erase i).erase j,
            (M k i * h (twoClusterProximity S_set p_eq p_eq (q t) k i) *
                (twoClusterProximity S_set p_eq p_eq (q t) k j - p_eq) +
              M k j * h (twoClusterProximity S_set p_eq p_eq (q t) k j) *
                (twoClusterProximity S_set p_eq p_eq (q t) k i - p_eq)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          by_cases hk_same : (k ∈ S ↔ i ∈ S)
          · rw [twoClusterProximity_eq_of_iff S p_eq (q t) hkj (hk_same.trans hsame),
              twoClusterProximity_eq_of_iff S p_eq (q t) hki hk_same]; ring
          · have hMki : M k i = 0 := ite_eq_right (fun h_and ↦ hk_same h_and.2)
            have hMkj : M k j = 0 :=
              ite_eq_right (fun h_and ↦ hk_same (h_and.2.trans hsame.symm))
            rw [hMki, hMkj]; ring
        rw [hMij, hMji, hsum0, add_zero]
        have hmul := congrArg (2 * m * ·) hroot
        have hdiv : 2 * m * ((μ / m) * p_eq) = 2 * μ * p_eq := by field_simp [hm]
        linarith [show (m + m) * h p_eq * (1 - p_eq) - 2 * μ * p_eq =
          2 * m * (h p_eq * (1 - p_eq)) - 2 * μ * p_eq by ring]
      rw [hfun, hdrift0]
      exact hasDerivAt_const t p_eq
    · have hfun : (fun u ↦ twoClusterProximity S_set p_eq p_eq (q u) i j) = q :=
        funext fun u ↦ twoClusterProximity_eq_of_not_iff S p_eq (q u) hsame
      have hdrift_inter : proximityDrift μ M h (twoClusterProximity S_set p_eq p_eq (q t)) i j =
          -2 * μ * q t := by
        rw [proximityDrift_eq_sum_sub μ M h _ hij,
          twoClusterProximity_eq_of_not_iff S p_eq (q t) hsame]
        have hsum0 : ∑ k : Fin N,
            (M k i * h (twoClusterProximity S_set p_eq p_eq (q t) k i) *
                (twoClusterProximity S_set p_eq p_eq (q t) k j - q t) +
              M k j * h (twoClusterProximity S_set p_eq p_eq (q t) k j) *
                (twoClusterProximity S_set p_eq p_eq (q t) k i - q t)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h1 : M k i * h (twoClusterProximity S_set p_eq p_eq (q t) k i) *
              (twoClusterProximity S_set p_eq p_eq (q t) k j - q t) = 0 := by
            by_cases hki : k ≠ i ∧ (k ∈ S ↔ i ∈ S)
            · rw [twoClusterProximity_eq_of_not_iff S p_eq (q t)
                (fun hkj ↦ hsame (hki.2.symm.trans hkj)), sub_self, mul_zero]
            · rw [show M k i = 0 from ite_eq_right hki, zero_mul, zero_mul]
          have h2 : M k j * h (twoClusterProximity S_set p_eq p_eq (q t) k j) *
              (twoClusterProximity S_set p_eq p_eq (q t) k i - q t) = 0 := by
            by_cases hkj : k ≠ j ∧ (k ∈ S ↔ j ∈ S)
            · rw [twoClusterProximity_eq_of_not_iff S p_eq (q t)
                (fun hki ↦ hsame (hki.symm.trans hkj.2)), sub_self, mul_zero]
            · rw [show M k j = 0 from ite_eq_right hkj, zero_mul, zero_mul]
          rw [h1, h2, add_zero]
        rw [hsum0]; ring
      rw [hfun, hdrift_inter]
      exact (((Real.hasDerivAt_exp (-2 * μ * t)).comp t
        ((hasDerivAt_id t).const_mul (-2 * μ))).const_mul p_eq).congr_deriv (by ring)

private lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases ha : a ∈ s
  · rw [Finset.card_erase_of_mem ha]; omega
  · rw [Finset.erase_eq_of_notMem ha]; omega

private lemma sum_sub_min_le_of_effectiveMigration {N : ℕ} (h2 : 2 ≤ N) {μ b B p_min : ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP_mem : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (hP : IsProximityEquilibrium μ M h P)
    (heff : ∀ u v, u ≠ v → b ≤ M u v * h (P u v) ∧ M u v * h (P u v) ≤ B)
    (hp_min_le : ∀ {u v : Fin N}, u ≠ v → p_min ≤ P u v)
    {u v : Fin N} (huv : u ≠ v) {W : Finset (Fin N)} (hW : W ⊆ (Finset.univ.erase u).erase v) :
    b * ∑ r ∈ W, (P r u - p_min) ≤ 2 * μ + 2 * ((N : ℝ) - 2) * B * (P u v - p_min) := by
  have hd := hP.2.2 u v huv
  rw [proximityDrift_eq_sum_erase μ M h hP.1 hP.2.1 huv] at hd
  have hdir : 0 ≤ (M u v + M v u) * h (P u v) * (1 - P u v) := by
    have h1 := add_nonneg (hb.le.trans (heff _ _ huv).1) (hb.le.trans (heff _ _ huv.symm).1)
    rw [hP.2.1 v u] at h1; nlinarith [(hP_mem u v).2]
  have hsub : b * ∑ r ∈ W, (P r u - p_min) ≤
      b * ∑ r ∈ (Finset.univ.erase u).erase v, (P r u - p_min) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hW ?_) hb.le
    exact fun r hr _ ↦ sub_nonneg.mpr (hp_min_le (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1)
  have hcard : ((Finset.univ.erase u).erase v).card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
  have hpt : ∀ r ∈ (Finset.univ.erase u).erase v,
      b * (P r u - p_min) - 2 * B * (P u v - p_min) ≤
        M r u * h (P r u) * (P r v - P u v) + M r v * h (P r v) * (P r u - P u v) := by
    intro r hr
    have hrv : r ≠ v := (Finset.mem_erase.mp hr).1
    have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hd0 : 0 ≤ P u v - p_min := sub_nonneg.mpr (hp_min_le huv)
    have ha : - (B * (P u v - p_min)) ≤ M r u * h (P r u) * (P r v - P u v) := by
      rw [show P r v - P u v = (P r v - p_min) - (P u v - p_min) by ring, mul_sub]
      linarith [mul_nonneg (hb.le.trans (heff _ _ hru).1) (sub_nonneg.mpr (hp_min_le hrv)),
        mul_le_mul_of_nonneg_right (heff _ _ hru).2 hd0]
    have hb' : b * (P r u - p_min) - B * (P u v - p_min) ≤
        M r v * h (P r v) * (P r u - P u v) := by
      rw [show P r u - P u v = (P r u - p_min) - (P u v - p_min) by ring, mul_sub]
      linarith [mul_le_mul_of_nonneg_right (heff _ _ hrv).1 (sub_nonneg.mpr (hp_min_le hru)),
        mul_le_mul_of_nonneg_right (heff _ _ hrv).2 hd0]
    linarith
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_sub h2, Nat.cast_ofNat] at hsum_pt
  have hmu_le : 2 * μ * P u v ≤ 2 * μ := by nlinarith [hμ, (hP_mem u v).2]
  linarith [show ((N : ℝ) - 2) * (2 * B * (P u v - p_min)) =
    2 * ((N : ℝ) - 2) * B * (P u v - p_min) by ring]

private lemma sum_max_sub_le_of_effectiveMigration {N : ℕ} (h2 : 2 ≤ N) {μ b B p_max : ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP_mem : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (hP : IsProximityEquilibrium μ M h P)
    (heff : ∀ u v, u ≠ v → b ≤ M u v * h (P u v) ∧ M u v * h (P u v) ≤ B)
    (hp_max_ge : ∀ {u v : Fin N}, u ≠ v → P u v ≤ p_max)
    {u v : Fin N} (huv : u ≠ v) {W : Finset (Fin N)} (hW : W ⊆ (Finset.univ.erase u).erase v) :
    b * ∑ r ∈ W, (p_max - P r u) ≤ 2 * B + 2 * ((N : ℝ) - 2) * B * (p_max - P u v) := by
  have hd := hP.2.2 u v huv
  rw [proximityDrift_eq_sum_erase μ M h hP.1 hP.2.1 huv] at hd
  have hdir : (M u v + M v u) * h (P u v) * (1 - P u v) ≤ 2 * B := by
    have h1 := add_le_add (heff _ _ huv).2 (heff _ _ huv.symm).2
    rw [hP.2.1 v u] at h1
    have hB : 0 ≤ B := hb.le.trans ((heff _ _ huv).1.trans (heff _ _ huv).2)
    nlinarith [(hP_mem u v).1, (hP_mem u v).2]
  have hsub : b * ∑ r ∈ W, (p_max - P r u) ≤
      b * ∑ r ∈ (Finset.univ.erase u).erase v, (p_max - P r u) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hW ?_) hb.le
    exact fun r hr _ ↦ sub_nonneg.mpr (hp_max_ge (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1)
  have hcard : ((Finset.univ.erase u).erase v).card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
  have hpt : ∀ r ∈ (Finset.univ.erase u).erase v,
      b * (p_max - P r u) - 2 * B * (p_max - P u v) ≤
        -(M r u * h (P r u) * (P r v - P u v) + M r v * h (P r v) * (P r u - P u v)) := by
    intro r hr
    have hrv : r ≠ v := (Finset.mem_erase.mp hr).1
    have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hd0 : 0 ≤ p_max - P u v := sub_nonneg.mpr (hp_max_ge huv)
    have ha : - (B * (p_max - P u v)) ≤ M r u * h (P r u) * (P u v - P r v) := by
      rw [show P u v - P r v = (p_max - P r v) - (p_max - P u v) by ring, mul_sub]
      linarith [mul_nonneg (hb.le.trans (heff _ _ hru).1) (sub_nonneg.mpr (hp_max_ge hrv)),
        mul_le_mul_of_nonneg_right (heff _ _ hru).2 hd0]
    have hb' : b * (p_max - P r u) - B * (p_max - P u v) ≤
        M r v * h (P r v) * (P u v - P r u) := by
      rw [show P u v - P r u = (p_max - P r u) - (p_max - P u v) by ring, mul_sub]
      linarith [mul_le_mul_of_nonneg_right (heff _ _ hrv).1 (sub_nonneg.mpr (hp_max_ge hru)),
        mul_le_mul_of_nonneg_right (heff _ _ hrv).2 hd0]
    linarith
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_sub h2, Nat.cast_ofNat, Finset.sum_neg_distrib] at hsum_pt
  have hmu_nonneg : 0 ≤ 2 * μ * P u v := mul_nonneg (mul_nonneg zero_le_two hμ) (hP_mem u v).1
  linarith [show ((N : ℝ) - 2) * (2 * B * (p_max - P u v)) =
    2 * ((N : ℝ) - 2) * B * (p_max - P u v) by ring]

/-- **Quantitative large-metapopulation homogenization under uniformly positive effective
migration**: for `5 ≤ N`, `0 ≤ μ`, `0 < b`, and any (possibly asymmetric) migration matrix `M` and
proximity equilibrium `P` with `P u v ∈ [0, 1]` and `b ≤ M u v * h (P u v) ≤ B` for all `u ≠ v`,
every pair of off-diagonal entries satisfies
`|P x y - P x' y'| ≤ (μ + B) * (5 * b + 6 * B) / (b ^ 2 * (N - 4))`. -/
theorem abs_sub_equilibrium_le_of_effectiveMigration_bounds {N : ℕ} (h5 : 5 ≤ N) {μ b B : ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP_mem : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (hP : IsProximityEquilibrium μ M h P)
    (heff : ∀ u v, u ≠ v → b ≤ M u v * h (P u v) ∧ M u v * h (P u v) ≤ B)
    {x y x' y' : Fin N} (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    |P x y - P x' y'| ≤ (μ + B) * (5 * b + 6 * B) / (b ^ 2 * ((N : ℝ) - 4)) := by
  have h2 : 2 ≤ N := by omega
  let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hne_01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fun h_eq ↦
    absurd (congrArg Fin.val h_eq) (by dsimp; omega)
  have hoff_ne : offDiag.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_01⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image offDiag (fun p ↦ P p.1 p.2) hoff_ne
  obtain ⟨⟨i₁, j₁⟩, hmax_mem, hmax_ge⟩ :=
    Finset.exists_max_image offDiag (fun p ↦ P p.1 p.2) hoff_ne
  have hij₀ : i₀ ≠ j₀ := (Finset.mem_filter.mp hmin_mem).2
  have hij₁ : i₁ ≠ j₁ := (Finset.mem_filter.mp hmax_mem).2
  let p_min := P i₀ j₀
  let p_max := P i₁ j₁
  have hp_min_le : ∀ {u v : Fin N}, u ≠ v → p_min ≤ P u v := fun {u v} huv ↦
    hmin_le (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have hp_max_ge : ∀ {u v : Fin N}, u ≠ v → P u v ≤ p_max := fun {u v} huv ↦
    hmax_ge (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have hd_nonneg : 0 ≤ p_max - p_min := sub_nonneg.mpr (hp_min_le hij₁)
  have hB : 0 ≤ B := hb.le.trans ((heff _ _ hij₀).1.trans (heff _ _ hij₀).2)
  let U : Finset (Fin N) := (((Finset.univ.erase i₀).erase j₀).erase i₁).erase j₁
  have hU_sub₀ : U ⊆ (Finset.univ.erase i₀).erase j₀ :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hU_sub₁ : U ⊆ (Finset.univ.erase i₁).erase j₁ := fun k hk ↦ by
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact ⟨hk.1, hk.2.1⟩
  have hU_card_lb : N - 4 ≤ U.card := by
    have c1 := card_le_card_erase_add_one (Finset.univ : Finset (Fin N)) i₀
    have c2 := card_le_card_erase_add_one (Finset.univ.erase i₀) j₀
    have c3 := card_le_card_erase_add_one ((Finset.univ.erase i₀).erase j₀) i₁
    have c4 := card_le_card_erase_add_one (((Finset.univ.erase i₀).erase j₀).erase i₁) j₁
    rw [Finset.card_univ, Fintype.card_fin] at c1; dsimp only [U]; omega
  have hU_card_ub : U.card ≤ N := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U
  have h5R : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h5
  have hU_lbR : (N : ℝ) - 4 ≤ (U.card : ℝ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_sub (by omega : 4 ≤ N)]; exact_mod_cast hU_card_lb
  have hU_ubR : (U.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hU_card_ub
  have hstep1_min : b * ∑ k ∈ U, (P k i₀ - p_min) ≤ 2 * μ := by
    have h := sum_sub_min_le_of_effectiveMigration h2 hμ hb hP_mem hP heff hp_min_le hij₀ hU_sub₀
    dsimp only [p_min] at h; linarith
  have hstep1_max : b * ∑ k ∈ U, (p_max - P k i₁) ≤ 2 * B := by
    have h := sum_max_sub_le_of_effectiveMigration h2 hμ hb hP_mem hP heff hp_max_ge hij₁ hU_sub₁
    dsimp only [p_max] at h; linarith
  have hstep2 : ∀ k ∈ U, ((N : ℝ) - 3) * b * (p_max - p_min) ≤
      2 * (μ + B) + 2 * ((N : ℝ) - 2) * B * ((P k i₀ - p_min) + (p_max - P k i₁)) := by
    intro k hk
    have hki₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (hU_sub₀ hk)).2).1
    have hki₁ : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (hU_sub₁ hk)).2).1
    let V : Finset (Fin N) := ((Finset.univ.erase k).erase i₀).erase i₁
    have hV_sub₀ : V ⊆ (Finset.univ.erase k).erase i₀ := Finset.erase_subset _ _
    have hV_sub₁ : V ⊆ (Finset.univ.erase k).erase i₁ := fun s hs ↦ by
      simp only [V, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
      exact ⟨hs.1, hs.2.2⟩
    have hV_lb : (N : ℝ) - 3 ≤ (V.card : ℝ) := by
      have c1 := card_le_card_erase_add_one (Finset.univ : Finset (Fin N)) k
      have c2 := card_le_card_erase_add_one (Finset.univ.erase k) i₀
      have c3 := card_le_card_erase_add_one ((Finset.univ.erase k).erase i₀) i₁
      rw [Finset.card_univ, Fintype.card_fin] at c1
      have hnat : N - 3 ≤ V.card := by dsimp only [V]; omega
      rw [← Nat.cast_ofNat, ← Nat.cast_sub (by omega : 3 ≤ N)]; exact_mod_cast hnat
    have hs1 := sum_sub_min_le_of_effectiveMigration h2 hμ hb hP_mem hP heff hp_min_le hki₀ hV_sub₀
    have hs2 := sum_max_sub_le_of_effectiveMigration h2 hμ hb hP_mem hP heff hp_max_ge hki₁ hV_sub₁
    have hsum_eq : b * ∑ s ∈ V, (P s k - p_min) + b * ∑ s ∈ V, (p_max - P s k) =
        (V.card : ℝ) * b * (p_max - p_min) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hc : ∀ s ∈ V, (P s k - p_min) + (p_max - P s k) = p_max - p_min := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_mul : ((N : ℝ) - 3) * b * (p_max - p_min) ≤ (V.card : ℝ) * b * (p_max - p_min) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV_lb hb.le) hd_nonneg
    linarith
  have hsum2 := Finset.sum_le_sum hstep2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hsum2
  have hmul_b := mul_le_mul_of_nonneg_left hsum2 hb.le
  have h_lhs : ((N : ℝ) - 3) * (((N : ℝ) - 4) * b ^ 2 * (p_max - p_min)) ≤
      b * ((U.card : ℝ) * (((N : ℝ) - 3) * b * (p_max - p_min))) := by
    have h1 : ((N : ℝ) - 4) * (((N : ℝ) - 3) * b * (p_max - p_min)) ≤
        (U.card : ℝ) * (((N : ℝ) - 3) * b * (p_max - p_min)) :=
      mul_le_mul_of_nonneg_right hU_lbR (mul_nonneg (mul_nonneg (by linarith) hb.le) hd_nonneg)
    linarith [mul_le_mul_of_nonneg_left h1 hb.le,
      show ((N : ℝ) - 3) * (((N : ℝ) - 4) * b ^ 2 * (p_max - p_min)) =
        b * (((N : ℝ) - 4) * (((N : ℝ) - 3) * b * (p_max - p_min))) by ring]
  have h_rhs : b * ((U.card : ℝ) * (2 * (μ + B)) +
        2 * ((N : ℝ) - 2) * B * (∑ k ∈ U, (P k i₀ - p_min) + ∑ k ∈ U, (p_max - P k i₁))) ≤
      ((N : ℝ) - 3) * ((μ + B) * (5 * b + 6 * B)) := by
    have h1 : (U.card : ℝ) * (2 * b * (μ + B)) ≤ 5 * ((N : ℝ) - 3) * b * (μ + B) := by
      have hN_ineq : 2 * (U.card : ℝ) ≤ 5 * ((N : ℝ) - 3) := by linarith
      linarith [mul_le_mul_of_nonneg_right hN_ineq (mul_nonneg hb.le (add_nonneg hμ hB))]
    have h2' : 2 * ((N : ℝ) - 2) * B * (b * ∑ k ∈ U, (P k i₀ - p_min) +
          b * ∑ k ∈ U, (p_max - P k i₁)) ≤ 6 * ((N : ℝ) - 3) * B * (μ + B) := by
      have hsum_ub : b * ∑ k ∈ U, (P k i₀ - p_min) + b * ∑ k ∈ U, (p_max - P k i₁) ≤
          2 * (μ + B) := by linarith
      have h1a := mul_le_mul_of_nonneg_left hsum_ub
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((N : ℝ) - 2)) hB)
      have hN2 : 2 * ((N : ℝ) - 2) ≤ 3 * ((N : ℝ) - 3) := by linarith
      linarith [h1a, mul_le_mul_of_nonneg_right hN2 (mul_nonneg hB (add_nonneg hμ hB))]
    linarith [show b * ((U.card : ℝ) * (2 * (μ + B)) +
          2 * ((N : ℝ) - 2) * B * (∑ k ∈ U, (P k i₀ - p_min) + ∑ k ∈ U, (p_max - P k i₁))) =
        (U.card : ℝ) * (2 * b * (μ + B)) +
          2 * ((N : ℝ) - 2) * B * (b * ∑ k ∈ U, (P k i₀ - p_min) +
            b * ∑ k ∈ U, (p_max - P k i₁)) by ring,
      show 5 * ((N : ℝ) - 3) * b * (μ + B) + 6 * ((N : ℝ) - 3) * B * (μ + B) =
        ((N : ℝ) - 3) * ((μ + B) * (5 * b + 6 * B)) by ring]
  have hcancel : ((N : ℝ) - 4) * b ^ 2 * (p_max - p_min) ≤ (μ + B) * (5 * b + 6 * B) :=
    le_of_mul_le_mul_left (h_lhs.trans (hmul_b.trans h_rhs)) (by linarith)
  have hden : 0 < b ^ 2 * ((N : ℝ) - 4) := mul_pos (sq_pos_of_pos hb) (by linarith)
  have hosc : p_max - p_min ≤ (μ + B) * (5 * b + 6 * B) / (b ^ 2 * ((N : ℝ) - 4)) := by
    rw [le_div_iff₀ hden]; linarith
  exact (abs_sub_le_iff.mpr
    ⟨by linarith [hp_max_ge hxy, hp_min_le hx'y'],
     by linarith [hp_max_ge hx'y', hp_min_le hxy]⟩).trans hosc

end SymmetryBreaking

end Papers.arxiv_2503_22784
