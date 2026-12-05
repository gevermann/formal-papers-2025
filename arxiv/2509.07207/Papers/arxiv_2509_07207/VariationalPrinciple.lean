module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_07207.QuadraticLemma
public import Papers.arxiv_2509_07207.Defs
public import Papers.arxiv_2509_07207.Dynamics
import Mathlib.Tactic

/-!
# Generalized Variational Principle for Accelerated Sticky Particles

Formalization of the generalized variational principle (GVP) for the discrete accelerated
pressureless gas model on `ℝ` under non-increasing initial accelerations (`arXiv:2509.07207`,
Section 3), proved under standard Lean axioms.

## Main declarations
- `two_particle_crossing_lt_accel`, `two_particle_crossing_ge_accel`: two-particle parabolic
  trajectory crossing dichotomy after collision at time `T > 0`.
- `quadratic_lemma`: quadratic comparison lemma (Lemma 3.2).
- `evolvedCoord`, `clusterAvgPos`, `IsGVPLeftEndpoint`, `IsGVPRightEndpoint`: evolved particle
  coordinates, cluster average positions, and left/right endpoint GVP predicates.
- `gvp_split_ineq`: cluster split inequality (Theorem 3.1(1)).
- `gvp_left_endpoint_iff`, `gvp_right_endpoint_iff`: left and right cluster endpoint
  characterizations `(GVP_{γ_g})` and `(GVP_{γ_d})` (Theorem 3.1(2)–(3)).
- `gvp_cluster_interval_iff`: full cluster interval characterization (Remark 3.3).
- `gvp_unaccelerated_specialization`: specialization to zero initial acceleration.
- `threeParticleCascadeConfig_gvp_witness`: concrete non-vacuity witness on
  `threeParticleCascadeConfig` at `t = 1`.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory

/-! ### Two-Particle Parabola Crossing Cases and Quadratic Comparison Lemma -/

/-- Two-particle parabola crossing when `θ₁ < θ₂` and the collision at `T` is transversal
(`v₂ + T * θ₂ < v₁ + T * θ₁`): the trajectories meet again at a unique time `t₂ > T`, with
`y₂(t) < y₁(t)` on `(T, t₂)` and `y₁(t) < y₂(t)` for all `t > t₂` (in particular `y₁(t) < y₂(t)`
for all `t < T`, giving `x₁ < x₂` whenever `0 < T`). -/
theorem two_particle_crossing_lt_accel {x₁ x₂ v₁ v₂ θ₁ θ₂ T : ℝ}
    (hcol : x₁ + T * v₁ + (1 / 2 : ℝ) * T ^ 2 * θ₁ =
      x₂ + T * v₂ + (1 / 2 : ℝ) * T ^ 2 * θ₂)
    (hθ : θ₁ < θ₂) (htrans : v₂ + T * θ₂ < v₁ + T * θ₁) :
    ∃ t₂ > T,
      x₁ + t₂ * v₁ + (1 / 2 : ℝ) * t₂ ^ 2 * θ₁ =
        x₂ + t₂ * v₂ + (1 / 2 : ℝ) * t₂ ^ 2 * θ₂ ∧
      (∀ t ∈ Set.Ioo T t₂,
        x₂ + t * v₂ + (1 / 2 : ℝ) * t ^ 2 * θ₂ <
          x₁ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * θ₁) ∧
      (∀ t > t₂,
        x₁ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * θ₁ <
          x₂ + t * v₂ + (1 / 2 : ℝ) * t ^ 2 * θ₂) := by
  set dθ : ℝ := θ₂ - θ₁
  have hdθ : 0 < dθ := sub_pos.mpr hθ
  set t₂ : ℝ := T + 2 * ((v₁ + T * θ₁) - (v₂ + T * θ₂)) / dθ
  have ht₂ : T < t₂ := by
    have hfrac : 0 < 2 * ((v₁ + T * θ₁) - (v₂ + T * θ₂)) / dθ := div_pos (by linarith) hdθ
    dsimp [t₂]; linarith
  have hfac : ∀ t : ℝ,
      (x₂ + t * v₂ + (1 / 2 : ℝ) * t ^ 2 * θ₂) -
        (x₁ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * θ₁) =
      (1 / 2 : ℝ) * dθ * (t - T) * (t - t₂) := fun t ↦ by
    have hT_eq : (x₂ - x₁) + T * (v₂ - v₁) + (1 / 2 : ℝ) * T ^ 2 * dθ = 0 := by
      dsimp [dθ]; linarith
    have ht₂_eq : dθ * (t₂ - T) = 2 * ((v₁ + T * θ₁) - (v₂ + T * θ₂)) := by
      dsimp [t₂]; field_simp [hdθ.ne']; ring
    calc
      (x₂ + t * v₂ + (1 / 2 : ℝ) * t ^ 2 * θ₂) - (x₁ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * θ₁)
        = ((x₂ - x₁) + T * (v₂ - v₁) + (1 / 2 : ℝ) * T ^ 2 * dθ) +
            (t - T) * ((v₂ + T * θ₂) - (v₁ + T * θ₁)) + (1 / 2 : ℝ) * dθ * (t - T) ^ 2 := by
          dsimp [dθ]; ring
      _ = (t - T) * (-(1 / 2 : ℝ) * (dθ * (t₂ - T))) + (1 / 2 : ℝ) * dθ * (t - T) ^ 2 := by
          rw [hT_eq, ht₂_eq]; ring
      _ = (1 / 2 : ℝ) * dθ * (t - T) * (t - t₂) := by ring
  refine ⟨t₂, ht₂, ?_, ?_, ?_⟩
  · have h0 := hfac t₂; rw [sub_self, mul_zero] at h0; linarith
  · intro t ht; have := hfac t
    have : (1 / 2 : ℝ) * dθ * (t - T) * (t - t₂) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hdθ) (sub_pos.mpr ht.1))
        (sub_neg.mpr ht.2)
    linarith
  · intro t ht; have := hfac t
    have : 0 < (1 / 2 : ℝ) * dθ * (t - T) * (t - t₂) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hdθ) (sub_pos.mpr (lt_trans ht₂ ht)))
        (sub_pos.mpr ht)
    linarith

/-- Two-particle parabola crossing when `θ₂ ≤ θ₁`: once initially ordered particles (`x₁ < x₂`)
collide at `T > 0`, `y₂(t) < y₁(t)` holds for all `t > T`. -/
theorem two_particle_crossing_ge_accel {x₁ x₂ v₁ v₂ θ₁ θ₂ T : ℝ}
    (hx : x₁ < x₂) (hT : 0 < T)
    (hcol : x₁ + T * v₁ + (1 / 2 : ℝ) * T ^ 2 * θ₁ =
      x₂ + T * v₂ + (1 / 2 : ℝ) * T ^ 2 * θ₂)
    (hθ : θ₂ ≤ θ₁) :
    ∀ t > T,
      x₂ + t * v₂ + (1 / 2 : ℝ) * t ^ 2 * θ₂ <
        x₁ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * θ₁ := by
  have h0 : quadraticEval θ₁ v₁ x₁ 0 < quadraticEval θ₂ v₂ x₂ 0 := by
    simpa [quadraticEval_def] using hx
  have hT_le : quadraticEval θ₂ v₂ x₂ T ≤ quadraticEval θ₁ v₁ x₁ T := by
    rw [quadraticEval_def, quadraticEval_def]; linarith
  intro t ht
  have hres := quadratic_gt_of_lt_of_ge hθ hT h0 hT_le t ht
  rw [quadraticEval_def, quadraticEval_def] at hres; linarith

/-- Quadratic comparison lemma (Lemma 3.2): if two distinct quadratic functions `Q₁, Q₂`
satisfy `a₂ ≤ a₁`, `Q₁ t₀ ≤ Q₂ t₀`, and `Q₂ t₁ ≤ Q₁ t₁` for `t₀ < t₁`, then `Q₂ s < Q₁ s`
for all `s > t₁`. -/
theorem quadratic_lemma {Q₁ Q₂ : ℝ → ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ t₀ t₁ : ℝ}
    (hQ₁ : Q₁ = fun t ↦ c₁ + b₁ * t + (1 / 2 : ℝ) * a₁ * t ^ 2)
    (hQ₂ : Q₂ = fun t ↦ c₂ + b₂ * t + (1 / 2 : ℝ) * a₂ * t ^ 2)
    (hne : Q₁ ≠ Q₂) (ha : a₂ ≤ a₁) (ht : t₀ < t₁)
    (h₀ : Q₁ t₀ ≤ Q₂ t₀) (h₁ : Q₂ t₁ ≤ Q₁ t₁) :
    ∀ s > t₁, Q₂ s < Q₁ s := by
  have hcoeff : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂ := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl, rfl⟩
    exact hne (hQ₁.trans hQ₂.symm)
  have h₀' : quadraticEval a₁ b₁ c₁ t₀ ≤ quadraticEval a₂ b₂ c₂ t₀ := by
    rw [quadraticEval_def, quadraticEval_def]; rw [hQ₁, hQ₂] at h₀; linarith
  have h₁' : quadraticEval a₂ b₂ c₂ t₁ ≤ quadraticEval a₁ b₁ c₁ t₁ := by
    rw [quadraticEval_def, quadraticEval_def]; rw [hQ₁, hQ₂] at h₁; linarith
  intro s hs; have hres := quadratic_gt_of_le_of_ge hcoeff ha ht h₀' h₁' s hs
  rw [quadraticEval_def, quadraticEval_def] at hres; rw [hQ₁, hQ₂]; linarith

/-! ### Generalized Variational Principle Definitions and Measure Bridges -/

/-- Evolved coordinate `η(t) = η + t * u₀(η) + (1 / 2) * t ^ 2 * γ₀(η)` at time `t`. -/
noncomputable def evolvedCoord {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t η : ℝ) : ℝ :=
  η + t * initialVelFn cfg η + (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg η

/-- Definitional unfolding of `evolvedCoord`. -/
theorem evolvedCoord_def {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t η : ℝ) :
    evolvedCoord cfg t η =
      η + t * initialVelFn cfg η + (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg η := by
  unfold evolvedCoord; rfl

/-- Evaluation of `evolvedCoord` at any point `η : ℝ`. -/
@[simp] theorem evolvedCoord_apply {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t η : ℝ) :
    evolvedCoord cfg t η =
      η + t * initialVelFn cfg η + (1 / 2 : ℝ) * t ^ 2 * initialAccelFn cfg η := by
  unfold evolvedCoord; rfl

/-- `P₀`-weighted average of `evolvedCoord cfg t` over `S ⊆ ℝ`. -/
noncomputable def clusterAvgPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (S : Set ℝ) : ℝ :=
  (∫ η in S, evolvedCoord cfg t η ∂(initialMassMeasure cfg)) /
    (initialMassMeasure cfg).real S

/-- Definitional unfolding of `clusterAvgPos`. -/
theorem clusterAvgPos_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) (S : Set ℝ) :
    clusterAvgPos cfg t S =
      (∫ η in S, evolvedCoord cfg t η ∂(initialMassMeasure cfg)) /
        (initialMassMeasure cfg).real S := by
  unfold clusterAvgPos; rfl

/-- Left-endpoint generalized variational condition `(GVP_{γ_g})` at time `t` and point `α`. -/
def IsGVPLeftEndpoint {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t α : ℝ) : Prop :=
  ∀ y₁ y₂ : ℝ, y₁ < α → α < y₂ →
    0 < (initialMassMeasure cfg).real (Set.Ico y₁ α) →
    0 < (initialMassMeasure cfg).real (Set.Ico α y₂) →
    clusterAvgPos cfg t (Set.Ico y₁ α) < clusterAvgPos cfg t (Set.Ico α y₂)

/-- Definitional characterization of `IsGVPLeftEndpoint`. -/
theorem IsGVPLeftEndpoint_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t α : ℝ) :
    IsGVPLeftEndpoint cfg t α ↔
      ∀ y₁ y₂ : ℝ, y₁ < α → α < y₂ →
        0 < (initialMassMeasure cfg).real (Set.Ico y₁ α) →
        0 < (initialMassMeasure cfg).real (Set.Ico α y₂) →
        clusterAvgPos cfg t (Set.Ico y₁ α) < clusterAvgPos cfg t (Set.Ico α y₂) :=
  Iff.rfl

/-- Right-endpoint generalized variational condition `(GVP_{γ_d})` at time `t` and point `β`. -/
def IsGVPRightEndpoint {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t β : ℝ) : Prop :=
  ∀ y₁ y₂ : ℝ, y₁ < β → β < y₂ →
    0 < (initialMassMeasure cfg).real (Set.Ioc y₁ β) →
    0 < (initialMassMeasure cfg).real (Set.Ioc β y₂) →
    clusterAvgPos cfg t (Set.Ioc y₁ β) < clusterAvgPos cfg t (Set.Ioc β y₂)

/-- Definitional characterization of `IsGVPRightEndpoint`. -/
theorem IsGVPRightEndpoint_def {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t β : ℝ) :
    IsGVPRightEndpoint cfg t β ↔
      ∀ y₁ y₂ : ℝ, y₁ < β → β < y₂ →
        0 < (initialMassMeasure cfg).real (Set.Ioc y₁ β) →
        0 < (initialMassMeasure cfg).real (Set.Ioc β y₂) →
        clusterAvgPos cfg t (Set.Ioc y₁ β) < clusterAvgPos cfg t (Set.Ioc β y₂) :=
  Iff.rfl

private lemma measure_finset_sum_apply' {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) : (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_restrict_finset_sum' {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) : (∑ j ∈ s, μ j).restrict A = ∑ j ∈ s, (μ j).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma integrable_finset_sum_measure'' {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) :
    Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hint a (Finset.mem_insert_self a s)).add_measure
      (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure'' {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (f : ℝ → ℝ) (hint : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
      (hint a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure'' s μ f fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)]

private lemma initialMassMeasure_real_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {S : Set ℝ} (hS : MeasurableSet S)
    [DecidablePred fun j : Fin N ↦ cfg.pos j ∈ S] :
    (initialMassMeasure cfg).real S =
      ∑ j ∈ Finset.univ.filter (fun j ↦ cfg.pos j ∈ S), cfg.mass j := by
  rw [Measure.real_def, initialMassMeasure_def, measure_finset_sum_apply', Finset.sum_filter]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hj : cfg.pos j ∈ S <;> simp [hj])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : cfg.pos j ∈ S <;> simp [hj, ENNReal.toReal_ofReal (cfg.pos_mass j).le]

private lemma setIntegral_initialMassMeasure_eq {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (S : Set ℝ) (f : ℝ → ℝ)
    [DecidablePred fun j : Fin N ↦ cfg.pos j ∈ S] :
    ∫ x in S, f x ∂(initialMassMeasure cfg) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ cfg.pos j ∈ S), cfg.mass j * f (cfg.pos j) := by
  have hrestrict : (initialMassMeasure cfg).restrict S =
      ∑ j : Fin N, ENNReal.ofReal (cfg.mass j) • (Measure.dirac (cfg.pos j)).restrict S := by
    rw [initialMassMeasure_def, measure_restrict_finset_sum']
    exact Finset.sum_congr rfl fun j _ ↦ Measure.restrict_smul _ _ _
  rw [hrestrict, integral_finset_sum_measure'' _ _ f fun j _ ↦
    (integrable_dirac (by simp : ‖f (cfg.pos j)‖ₑ < ⊤)).restrict.smul_measure
      ENNReal.ofReal_ne_top, Finset.sum_filter]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (cfg.pos_mass _).le,
    setIntegral_dirac f _ S, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : cfg.pos j ∈ S <;> simp [hj]

private lemma initialMassMeasure_real_pos_iff {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {S : Set ℝ} (hS : MeasurableSet S) :
    0 < (initialMassMeasure cfg).real S ↔ ∃ j : Fin N, cfg.pos j ∈ S := by
  classical
  rw [initialMassMeasure_real_eq cfg hS]; constructor
  · intro hpos; by_contra hnone; push Not at hnone
    have : Finset.univ.filter (fun j ↦ cfg.pos j ∈ S) = ∅ := by ext j; simp [hnone j]
    rw [this, Finset.sum_empty] at hpos; exact lt_irrefl 0 hpos
  · rintro ⟨j, hj⟩; exact Finset.sum_pos (fun i _ ↦ cfg.pos_mass i)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private lemma clusterAvgPos_eq_blockPos {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (B : ClusterBlock N) (hmem : ∀ j : Fin N, cfg.pos j ∈ S ↔ B.left ≤ j ∧ j ≤ B.right) :
    clusterAvgPos cfg t S = blockPos cfg B t := by
  classical
  have hfil : Finset.univ.filter (fun j ↦ cfg.pos j ∈ S) = Finset.Icc B.left B.right := by
    ext j; simpa using hmem j
  rw [clusterAvgPos_def, setIntegral_initialMassMeasure_eq, initialMassMeasure_real_eq cfg hS,
    hfil, blockPos_def, blockMass_def]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-! ### Cluster Split Algebra and Collision-Stage Induction -/

private lemma finset_Icc_split {N : ℕ} (a k b : Fin N) (hak : a ≤ k) (hkb : k < b) :
    Finset.Icc a b =
      Finset.Icc a k ∪ Finset.Icc ⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩ b := by
  ext j; have : a.val ≤ k.val := hak; have : k.val < b.val := hkb
  simp only [Finset.mem_Icc, Finset.mem_union, Fin.le_def]; omega

private lemma finset_Icc_split_disjoint {N : ℕ} (a k b : Fin N) (hkb : k < b) :
    Disjoint (Finset.Icc a k) (Finset.Icc ⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩ b) :=
  Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    simp only [Finset.mem_Icc, Fin.le_def] at hj₁ hj₂; omega

private lemma blockMass_split {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) :
    blockMass cfg ⟨a, b, le_trans hak hkb.le⟩ =
      blockMass cfg ⟨a, k, hak⟩ +
        blockMass cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ := by
  rw [blockMass_def, blockMass_def, blockMass_def, finset_Icc_split a k b hak hkb,
    Finset.sum_union (finset_Icc_split_disjoint a k b hkb)]

private lemma blockPos_split {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) (t : ℝ) :
    blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t =
      (blockMass cfg ⟨a, k, hak⟩ * blockPos cfg ⟨a, k, hak⟩ t +
        blockMass cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ *
          blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t) /
      (blockMass cfg ⟨a, k, hak⟩ +
        blockMass cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩) := by
  set B₁ : ClusterBlock N := ⟨a, k, hak⟩
  set B₂ : ClusterBlock N := ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩
  have h1 : blockMass cfg B₁ * blockPos cfg B₁ t = ∑ j ∈ Finset.Icc a k,
      cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j) := by
    rw [blockPos_def]; exact mul_div_cancel₀ _ (blockMass_pos cfg B₁).ne'
  have h2 : blockMass cfg B₂ * blockPos cfg B₂ t =
      ∑ j ∈ Finset.Icc ⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩ b,
        cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j) := by
    rw [blockPos_def]; exact mul_div_cancel₀ _ (blockMass_pos cfg B₂).ne'
  rw [blockPos_def cfg ⟨a, b, le_trans hak hkb.le⟩ t]
  change (∑ j ∈ Finset.Icc a b,
      cfg.mass j * (cfg.pos j + t * cfg.vel j + (1 / 2 : ℝ) * t ^ 2 * cfg.accel j)) /
      blockMass cfg ⟨a, b, le_trans hak hkb.le⟩ = _
  rw [finset_Icc_split a k b hak hkb, Finset.sum_union (finset_Icc_split_disjoint a k b hkb),
    ← h1, ← h2, blockMass_split cfg hak hkb]

private lemma blockPos_split_at_adj {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k₁ k₂ b : Fin N} (hak : a ≤ k₁) (hkb : k₁ < b) (hadj : k₁.val + 1 = k₂.val)
    (hkb₂ : k₂ ≤ b) (t : ℝ) :
    blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t =
      (blockMass cfg ⟨a, k₁, hak⟩ * blockPos cfg ⟨a, k₁, hak⟩ t +
        blockMass cfg ⟨k₂, b, hkb₂⟩ * blockPos cfg ⟨k₂, b, hkb₂⟩ t) /
      (blockMass cfg ⟨a, k₁, hak⟩ + blockMass cfg ⟨k₂, b, hkb₂⟩) := by
  have h := blockPos_split cfg hak hkb t
  have heq : (⟨⟨k₁.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ : ClusterBlock N) =
      ⟨k₂, b, hkb₂⟩ := ClusterBlock.ext (Fin.ext hadj) rfl
  rwa [heq] at h

private lemma blockPos₀_lt_of_split {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) :
    blockPos₀ cfg ⟨a, k, hak⟩ <
      blockPos₀ cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ := by
  set k' : Fin N := ⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩
  set B₁ : ClusterBlock N := ⟨a, k, hak⟩; set B₂ : ClusterBlock N := ⟨k', b, hkb⟩
  have hB₁ : blockPos₀ cfg B₁ ≤ cfg.pos k := by
    rw [blockPos₀_def, div_le_iff₀ (blockMass_pos cfg B₁), blockMass_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ by
      rw [mul_comm (cfg.pos k)]; exact mul_le_mul_of_nonneg_left
        (cfg.strictMono_pos.monotone (Finset.mem_Icc.mp hj).2) (cfg.pos_mass j).le
  have hB₂ : cfg.pos k' ≤ blockPos₀ cfg B₂ := by
    rw [blockPos₀_def, le_div_iff₀ (blockMass_pos cfg B₂), blockMass_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ by
      rw [mul_comm (cfg.pos k')]; exact mul_le_mul_of_nonneg_left
        (cfg.strictMono_pos.monotone (Finset.mem_Icc.mp hj).1) (cfg.pos_mass j).le
  have hlt : cfg.pos k < cfg.pos k' :=
    cfg.strictMono_pos (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val))
  linarith

private lemma blockAccel_le_of_split {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) :
    blockAccel cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ ≤
      blockAccel cfg ⟨a, k, hak⟩ := by
  set k' : Fin N := ⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩
  rw [blockAccel_def, blockAccel_def, blockMass_def, blockMass_def]
  exact finset_weighted_avg_mono_split (fun i ↦ (cfg.pos_mass i).le)
    (by simpa [blockMass_def] using blockMass_pos cfg ⟨a, k, hak⟩)
    (by simpa [blockMass_def] using blockMass_pos cfg ⟨k', b, hkb⟩) fun i hi j hj ↦ hγ (by
      have : i.val ≤ k.val := (Finset.mem_Icc.mp hi).2
      have : k'.val ≤ j.val := (Finset.mem_Icc.mp hj).1
      exact Fin.le_def.mpr (by have : k'.val = k.val + 1 := rfl; omega))

private lemma blockPos_gt_of_le {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {a k b : Fin N} (hak : a ≤ k) (hkb : k < b)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hle : blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t₀ ≤
      blockPos cfg ⟨a, k, hak⟩ t₀) :
    ∀ s > t₀,
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ s <
        blockPos cfg ⟨a, k, hak⟩ s := by
  set k' : Fin N := ⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩
  set B₁ : ClusterBlock N := ⟨a, k, hak⟩; set B₂ : ClusterBlock N := ⟨k', b, hkb⟩
  have h0 : quadraticEval (blockAccel cfg B₁) (blockVel₀ cfg B₁) (blockPos₀ cfg B₁) 0 <
      quadraticEval (blockAccel cfg B₂) (blockVel₀ cfg B₂) (blockPos₀ cfg B₂) 0 := by
    simpa [quadraticEval_def] using blockPos₀_lt_of_split cfg hak hkb
  have ht₁ : quadraticEval (blockAccel cfg B₂) (blockVel₀ cfg B₂) (blockPos₀ cfg B₂) t₀ ≤
      quadraticEval (blockAccel cfg B₁) (blockVel₀ cfg B₁) (blockPos₀ cfg B₁) t₀ := by
    rw [quadraticEval_def, quadraticEval_def]
    linarith [blockPos_eq cfg B₂ t₀, blockPos_eq cfg B₁ t₀]
  intro s hs
  have hres := quadratic_gt_of_lt_of_ge (blockAccel_le_of_split cfg hγ hak hkb) ht₀ h0 ht₁ s hs
  rw [quadraticEval_def, quadraticEval_def] at hres
  linarith [blockPos_eq cfg B₂ s, blockPos_eq cfg B₁ s]

private lemma weighted_bounds_le {m₁ m₂ p₁ p₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (h : p₁ ≤ p₂) :
    p₁ ≤ (m₁ * p₁ + m₂ * p₂) / (m₁ + m₂) ∧ (m₁ * p₁ + m₂ * p₂) / (m₁ + m₂) ≤ p₂ :=
  ⟨(le_div_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith),
   (div_le_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)⟩

private lemma weighted_bounds_lt {m₁ m₂ p₁ p₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (h : p₁ < p₂) :
    p₁ < (m₁ * p₁ + m₂ * p₂) / (m₁ + m₂) ∧ (m₁ * p₁ + m₂ * p₂) / (m₁ + m₂) < p₂ :=
  ⟨(lt_div_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith),
   (div_lt_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)⟩

private lemma blockPos_split_bounds_of_ge {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) (t : ℝ)
    (hle : blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t ≤
      blockPos cfg ⟨a, k, hak⟩ t) :
    blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t ≤
      blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t ∧
    blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t ≤ blockPos cfg ⟨a, k, hak⟩ t := by
  let B₂ : ClusterBlock N := ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩
  have h := weighted_bounds_le (blockMass_pos cfg B₂) (blockMass_pos cfg ⟨a, k, hak⟩) hle
  rwa [add_comm (blockMass cfg B₂ * _), add_comm (blockMass cfg B₂),
    ← blockPos_split cfg hak hkb] at h

private lemma blockPos_split_bounds_of_le {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) (t : ℝ)
    (hle : blockPos cfg ⟨a, k, hak⟩ t ≤
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t) :
    blockPos cfg ⟨a, k, hak⟩ t ≤ blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t ∧
    blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t ≤
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t := by
  rw [blockPos_split cfg hak hkb t]
  exact weighted_bounds_le (blockMass_pos cfg _) (blockMass_pos cfg _) hle

private lemma blockPos_split_bounds_lt {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    {a k b : Fin N} (hak : a ≤ k) (hkb : k < b) (t : ℝ)
    (hlt : blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t <
      blockPos cfg ⟨a, k, hak⟩ t) :
    blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩ t <
      blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t ∧
    blockPos cfg ⟨a, b, le_trans hak hkb.le⟩ t < blockPos cfg ⟨a, k, hak⟩ t := by
  let B₂ : ClusterBlock N := ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkb b.isLt⟩, b, hkb⟩
  have h := weighted_bounds_lt (blockMass_pos cfg B₂) (blockMass_pos cfg ⟨a, k, hak⟩) hlt
  rwa [add_comm (blockMass cfg B₂ * _), add_comm (blockMass cfg B₂),
    ← blockPos_split cfg hak hkb] at h

private lemma chain_split_pos_le {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t z : ℝ) :
    ∀ (g : List (ClusterBlock N)) (hg : g ≠ []),
      g.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
      (∀ b ∈ g, blockPos cfg b t = z) →
      (∀ b ∈ g, ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
        blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t <
          blockPos cfg ⟨b.left, k, hlk⟩ t) →
      ∀ (B : ClusterBlock N), B.left = (g.head hg).left → B.right = (g.getLast hg).right →
        ∀ (k : Fin N) (hlk : B.left ≤ k) (hkr : k < B.right),
          blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ t ≤
            blockPos cfg ⟨B.left, k, hlk⟩ t
  | [], hg, _, _, _, _, _, _, _, _, _ => absurd rfl hg
  | [b], _, _, _, hsplit, B, hl, hr, k, hlk, hkr => by
    have hB : B = b := ClusterBlock.ext hl hr
    subst hB; exact le_of_lt (hsplit B List.mem_cons_self k hlk hkr)
  | b :: b' :: rest, _, hch, hconst, hsplit, B, hl, hr, k, hlk, hkr => by
    rw [List.isChain_cons_cons] at hch
    have hne_tail : b' :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.head_cons, List.getLast_cons hne_tail] at hl hr
    have hb_eq : blockPos cfg b t = z := hconst b List.mem_cons_self
    have htail_const := fun u hu ↦ hconst u (List.mem_cons_of_mem b hu)
    have htail_split := fun u hu ↦ hsplit u (List.mem_cons_of_mem b hu)
    rcases lt_trichotomy k.val b.right.val with hk_lt | hk_eq | hk_gt
    · have hk_lt' : k < b.right := Fin.mk_lt_mk.mpr hk_lt
      have hbk : b.left ≤ k := hl ▸ hlk
      have hb_bounds := blockPos_split_bounds_lt cfg hbk hk_lt' t
        (hsplit b List.mem_cons_self k hbk hk_lt')
      have hB₁ : (⟨B.left, k, hlk⟩ : ClusterBlock N) = ⟨b.left, k, hbk⟩ := ClusterBlock.ext hl rfl
      have hR_le : b'.left ≤ B.right := by
        have hhd := chain_head_le_getLast (b' :: rest) hne_tail hch.2
        simp only [List.head_cons] at hhd; exact hr ▸ hhd
      let R : ClusterBlock N := ⟨b'.left, B.right, hR_le⟩
      have hR_eq : blockPos cfg R t = z :=
        blockPos_merged_eq cfg (b' :: rest) hne_tail hch.2 R rfl hr t z htail_const
      have hbr_lt : b.right < B.right :=
        lt_of_lt_of_le (Fin.lt_def.mpr (by rw [← hch.1]; exact Nat.lt_succ_self _)) hR_le
      let k' : Fin N := ⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩
      have hsub_lt : blockPos cfg ⟨k', b.right, hk_lt'⟩ t < z := hb_eq ▸ hb_bounds.1
      have hB₂_lt : blockPos cfg ⟨k', B.right, hkr⟩ t < z := by
        rw [blockPos_split_at_adj cfg hk_lt' hbr_lt hch.1 hR_le t, hR_eq]
        exact (weighted_bounds_lt (blockMass_pos cfg _) (blockMass_pos cfg _) hsub_lt).2
      exact le_of_lt (lt_trans hB₂_lt (hB₁ ▸ hb_eq ▸ hb_bounds.2))
    · have hB₁ : (⟨B.left, k, hlk⟩ : ClusterBlock N) = b := ClusterBlock.ext hl (Fin.ext hk_eq)
      let B₂' : ClusterBlock N :=
        ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩
      have hB₂l : B₂'.left = ((b' :: rest).head hne_tail).left :=
        Fin.ext (by simp only [List.head_cons]; change k.val + 1 = b'.left.val; rw [hk_eq, hch.1])
      rw [hB₁, hb_eq,
        blockPos_merged_eq cfg (b' :: rest) hne_tail hch.2 B₂' hB₂l hr t z htail_const]
    · have : b.right.val < k.val := hk_gt; have : k.val < B.right.val := hkr
      have hb'k : b'.left ≤ k := Fin.le_def.mpr (by have := hch.1; omega)
      let R : ClusterBlock N := ⟨b'.left, B.right, le_trans hb'k hkr.le⟩
      have hR_eq : blockPos cfg R t = z :=
        blockPos_merged_eq cfg (b' :: rest) hne_tail hch.2 R rfl hr t z htail_const
      have hR_bounds := blockPos_split_bounds_of_ge cfg hb'k hkr t
        (chain_split_pos_le cfg t z (b' :: rest) hne_tail hch.2 htail_const htail_split R rfl hr k
          hb'k hkr)
      rw [hR_eq] at hR_bounds
      have hbr_k : b.right < k := Fin.mk_lt_mk.mpr hk_gt
      have hB₁_eq : (⟨B.left, k, hlk⟩ : ClusterBlock N) =
          ⟨b.left, k, le_trans b.le hbr_k.le⟩ := ClusterBlock.ext hl rfl
      have hR₁_eq : (⟨⟨b.right.val + 1, Nat.lt_of_le_of_lt hbr_k k.isLt⟩, k, hbr_k⟩ :
          ClusterBlock N) = ⟨b'.left, k, hb'k⟩ := ClusterBlock.ext (Fin.ext hch.1) rfl
      have hb_le_R₁ : blockPos cfg b t ≤
          blockPos cfg ⟨⟨b.right.val + 1, Nat.lt_of_le_of_lt hbr_k k.isLt⟩, k, hbr_k⟩ t := by
        rw [hR₁_eq, hb_eq]; exact hR_bounds.2
      have hB₁_bounds := blockPos_split_bounds_of_le cfg b.le hbr_k t hb_le_R₁
      exact le_trans hR_bounds.1 (by rw [hB₁_eq]; exact hb_eq ▸ hB₁_bounds.1)

private def StageSplitInv {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (t₀ : ℝ) (P : ClusterPartition N) : Prop :=
  ∀ B ∈ P.blocks, ∀ (k : Fin N) (hlk : B.left ≤ k) (hkr : k < B.right),
    blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ t₀ ≤
      blockPos cfg ⟨B.left, k, hlk⟩ t₀ ∧
    ∀ s > t₀,
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ s <
        blockPos cfg ⟨B.left, k, hlk⟩ s

private lemma stageSplitInv_initial {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) :
    StageSplitInv cfg 0 (initialPartition N) := by
  intro B hB k hlk hkr; rw [initialPartition_blocks, List.mem_map] at hB
  rcases hB with ⟨i, _, rfl⟩; exact absurd (lt_of_le_of_lt hlk hkr) (lt_irrefl i)

private lemma stageSplitInv_merge {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂_pos : 0 < t₂)
    {P₁ : ClusterPartition N} (hinv₁ : StageSplitInv cfg t₁ P₁) :
    StageSplitInv cfg t₂ (mergePartition cfg P₁ t₂) := by
  obtain ⟨runs, hflat, hfa⟩ := mergePartition_coarsens cfg P₁ t₂
  intro B hB k hlk hkr; rcases List.mem_iff_getElem.mp hB with ⟨idx, hidx, rfl⟩
  have hfa' := List.forall₂_iff_get.mp hfa
  have hidx_runs : idx < runs.length := hfa'.1 ▸ hidx
  have hspec := hfa'.2 idx hidx hidx_runs
  dsimp only [List.get_eq_getElem] at hspec; rw [IsBlockUnion_def] at hspec
  rcases hspec with ⟨⟨hne_g, hch_g, hends_g⟩, hpos_g⟩
  rcases hends_g hne_g with ⟨hl_g, hr_g⟩
  have hsplit_g : ∀ b ∈ runs[idx], ∀ (m : Fin N) (hlm : b.left ≤ m) (hmr : m < b.right),
      blockPos cfg ⟨⟨m.val + 1, Nat.lt_of_le_of_lt hmr b.right.isLt⟩, b.right, hmr⟩ t₂ <
        blockPos cfg ⟨b.left, m, hlm⟩ t₂ := fun b hb m hlm hmr ↦
    (hinv₁ b (hflat ▸ List.mem_flatten.mpr
      ⟨runs[idx], List.getElem_mem hidx_runs, hb⟩) m hlm hmr).2 t₂ ht₁₂
  have hle := chain_split_pos_le cfg t₂
    (blockPos cfg (mergePartition cfg P₁ t₂).blocks[idx] t₂) runs[idx] hne_g hch_g hpos_g
    hsplit_g _ hl_g.symm hr_g.symm k hlk hkr
  exact ⟨hle, blockPos_gt_of_le cfg hγ hlk hkr ht₂_pos hle⟩

private lemma stageSplitInv_stages {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) :
    ∀ (stages : List (ℝ × ClusterPartition N)) (hne : stages ≠ []),
      ValidEvolutionStages cfg stages → 0 ≤ (stages.head hne).1 →
      StageSplitInv cfg (stages.head hne).1 (stages.head hne).2 →
      ∀ t : ℝ, (stages.head hne).1 < t →
        StageSplitInv cfg t (stageLookup (· < ·) stages hne t)
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [(t₁, P₁)], _, _, _, hinv₁, t, ht => by
    simp only [stageLookup_singleton]; intro B hB k hlk hkr
    exact ⟨le_of_lt ((hinv₁ B hB k hlk hkr).2 t ht),
      fun s hs ↦ (hinv₁ B hB k hlk hkr).2 s (lt_trans ht hs)⟩
  | (t₁, P₁) :: (t₂, P₂) :: rest, _, hvalid, ht₁_nonneg, hinv₁, t, ht => by
    rw [ValidEvolutionStages_def] at hvalid
    have hadj₁ := hvalid.2.1 ((t₁, P₁), (t₂, P₂)) (by simp)
    have ht₁₂ : t₁ < t₂ := hadj₁.1; have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁_nonneg ht₁₂
    have hP₂ : P₂ = mergePartition cfg P₁ t₂ := hadj₁.2.2
    have hinv₂ : StageSplitInv cfg t₂ P₂ := hP₂ ▸ stageSplitInv_merge cfg hγ ht₁₂ ht₂_pos hinv₁
    rw [stageLookup_cons_cons]; split_ifs with hlt₂
    · intro B hB k hlk hkr
      exact ⟨le_of_lt ((hinv₁ B hB k hlk hkr).2 t ht),
        fun s hs ↦ (hinv₁ B hB k hlk hkr).2 s (lt_trans ht hs)⟩
    · have hvalid_tail :=
        validStages_tail ((ValidEvolutionStages_def cfg _).mpr hvalid) (List.cons_ne_nil _ _)
      rcases eq_or_lt_of_le (le_of_not_gt hlt₂) with rfl | ht₂_lt
      · have hlookup :
            stageLookup (· < ·) ((t₂, P₂) :: rest) (List.cons_ne_nil _ _) t₂ = P₂ := by
          cases rest with
          | nil => simp only [stageLookup_singleton]
          | cons s₃ _ =>
            rw [stageLookup_cons_cons]; rw [ValidEvolutionStages_def] at hvalid_tail
            simp [(hvalid_tail.2.1 ((t₂, P₂), s₃) (by simp)).1]
        rwa [hlookup]
      · exact stageSplitInv_stages cfg hγ ((t₂, P₂) :: rest) (List.cons_ne_nil _ _)
          hvalid_tail ht₂_pos.le hinv₂ t ht₂_lt

private lemma stageSplitInv_clusterPartitionAt {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t) :
    StageSplitInv cfg t (clusterPartitionAt cfg t) := by
  rw [clusterPartitionAt_def]; have ht0 := evolutionSteps_head cfg
  exact stageSplitInv_stages cfg hγ (evolutionSteps cfg) (evolutionSteps_ne_nil cfg)
    (evolutionSteps_valid cfg) (by rw [ht0]) (by rw [ht0]; exact stageSplitInv_initial cfg)
    t (by rw [ht0]; exact ht)

private lemma exists_split_of_pred {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) (R : ℝ → Prop)
    (hL : R (cfg.pos B.left)) (hR : ¬ R (cfg.pos B.right))
    (hdown : ∀ {x y : ℝ}, x ≤ y → R y → R x) :
    ∃ (k : Fin N) (_ : B.left ≤ k) (hkr : k < B.right),
      (∀ j : Fin N, (cfg.pos B.left ≤ cfg.pos j ∧ R (cfg.pos j)) ↔ B.left ≤ j ∧ j ≤ k) ∧
      (∀ j : Fin N, (¬ R (cfg.pos j) ∧ cfg.pos j ≤ cfg.pos B.right) ↔
        (⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩ : Fin N) ≤ j ∧ j ≤ B.right) := by
  classical
  set T : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N ↦ cfg.pos B.left ≤ cfg.pos j ∧ R (cfg.pos j))
  have hB_mem : B.left ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hL⟩
  have hT_ne : T.Nonempty := ⟨B.left, hB_mem⟩; set k : Fin N := T.max' hT_ne
  have hk_R : R (cfg.pos k) := (Finset.mem_filter.mp (Finset.max'_mem T hT_ne)).2.2
  have hlk : B.left ≤ k := Finset.le_max' T B.left hB_mem
  have hkr : k < B.right := by
    by_contra hnot; exact hR (hdown (cfg.strictMono_pos.monotone (not_lt.mp hnot)) hk_R)
  refine ⟨k, hlk, hkr, fun j ↦ ⟨fun hj ↦ ⟨cfg.strictMono_pos.le_iff_le.mp hj.1,
    Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩,
    fun ⟨hlj, hjk⟩ ↦ ⟨cfg.strictMono_pos.monotone hlj,
      hdown (cfg.strictMono_pos.monotone hjk) hk_R⟩⟩, fun j ↦ ⟨fun ⟨hnR, hjr⟩ ↦ ⟨by
    by_contra hnot; exact hnR (hdown (cfg.strictMono_pos.monotone (not_lt.mp hnot)) hk_R),
    cfg.strictMono_pos.le_iff_le.mp hjr⟩, fun ⟨hkj, hjr⟩ ↦ ⟨fun hjR ↦ by
    have hkj' : k < j := hkj
    exact absurd (Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cfg.strictMono_pos.monotone (le_trans hlk hkj'.le), hjR⟩)) (not_le_of_gt hkj'),
    cfg.strictMono_pos.monotone hjr⟩⟩⟩

private lemma exists_split_Ico_Icc {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) {y : ℝ} (hy : y ∈ Set.Ioc (cfg.pos B.left) (cfg.pos B.right)) :
    ∃ (k : Fin N) (_ : B.left ≤ k) (hkr : k < B.right),
      (∀ j : Fin N, cfg.pos j ∈ Set.Ico (cfg.pos B.left) y ↔ B.left ≤ j ∧ j ≤ k) ∧
      (∀ j : Fin N, cfg.pos j ∈ Set.Icc y (cfg.pos B.right) ↔
        (⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩ : Fin N) ≤ j ∧ j ≤ B.right) := by
  simpa only [Set.mem_Ico, Set.mem_Icc, not_lt] using exists_split_of_pred cfg B (· < y)
    hy.1 (not_lt_of_ge hy.2) fun hxy hy' ↦ lt_of_le_of_lt hxy hy'

private lemma exists_split_Icc_Ioc {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (B : ClusterBlock N) {y : ℝ} (hy : y ∈ Set.Ico (cfg.pos B.left) (cfg.pos B.right)) :
    ∃ (k : Fin N) (_ : B.left ≤ k) (hkr : k < B.right),
      (∀ j : Fin N, cfg.pos j ∈ Set.Icc (cfg.pos B.left) y ↔ B.left ≤ j ∧ j ≤ k) ∧
      (∀ j : Fin N, cfg.pos j ∈ Set.Ioc y (cfg.pos B.right) ↔
        (⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩ : Fin N) ≤ j ∧ j ≤ B.right) := by
  simpa only [Set.mem_Icc, Set.mem_Ioc, not_le] using
    exists_split_of_pred cfg B (· ≤ y) hy.1 (not_le_of_gt hy.2) fun hxy hy' ↦ le_trans hxy hy'

/-- Generalized variational principle cluster split inequality (Theorem 3.1(1)): for `t > 0`,
if `γ₀` is non-increasing and `B = [α, β]` is a cluster at time `t`, then for any `y ∈ (α, β]`,
the `P₀`-average evolved position on `[y, β]` is at most that on `[α, y)`. -/
theorem gvp_split_ineq {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t)
    {B : ClusterBlock N} (hB : B ∈ (clusterPartitionAt cfg t).blocks)
    {y : ℝ} (hy : y ∈ Set.Ioc (cfg.pos B.left) (cfg.pos B.right)) :
    clusterAvgPos cfg t (Set.Icc y (cfg.pos B.right)) ≤
      clusterAvgPos cfg t (Set.Ico (cfg.pos B.left) y) := by
  obtain ⟨k, hlk, hkr, hmem₁, hmem₂⟩ := exists_split_Ico_Icc cfg B hy
  rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ico ⟨B.left, k, hlk⟩ hmem₁,
    clusterAvgPos_eq_blockPos cfg t measurableSet_Icc
      ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ hmem₂]
  exact (stageSplitInv_clusterPartitionAt cfg hγ ht B hB k hlk hkr).1

/-- Symmetric cluster split inequality on `[α, y]` and `(y, β]` for `y ∈ [α, β)`. -/
theorem gvp_split_ineq_Ioc {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t)
    {B : ClusterBlock N} (hB : B ∈ (clusterPartitionAt cfg t).blocks)
    {y : ℝ} (hy : y ∈ Set.Ico (cfg.pos B.left) (cfg.pos B.right)) :
    clusterAvgPos cfg t (Set.Ioc y (cfg.pos B.right)) ≤
      clusterAvgPos cfg t (Set.Icc (cfg.pos B.left) y) := by
  obtain ⟨k, hlk, hkr, hmem₁, hmem₂⟩ := exists_split_Icc_Ioc cfg B hy
  rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Icc ⟨B.left, k, hlk⟩ hmem₁,
    clusterAvgPos_eq_blockPos cfg t measurableSet_Ioc
      ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ hmem₂]
  exact (stageSplitInv_clusterPartitionAt cfg hγ ht B hB k hlk hkr).1

/-! ### Endpoint Characterizations (Theorem 3.1(2)–(3)), Remark 3.3, and Specializations -/

private lemma block_suffix_avg {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    (b : ClusterBlock N)
    (hsplit : ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t ≤
        blockPos cfg ⟨b.left, k, hlk⟩ t)
    {j₁ : Fin N} (hbl : b.left ≤ j₁) (hjr : j₁ ≤ b.right) :
    blockPos cfg ⟨j₁, b.right, hjr⟩ t ≤ blockPos cfg b t := by
  rcases eq_or_lt_of_le hbl with hleft | hlt
  · rw [show (⟨j₁, b.right, hjr⟩ : ClusterBlock N) = b from ClusterBlock.ext hleft.symm rfl]
  · have hlt_val : b.left.val < j₁.val := hlt
    let k : Fin N := ⟨j₁.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j₁.isLt⟩
    have hbk : b.left ≤ k := Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt_val)
    have hkr : k < b.right :=
      Fin.lt_def.mpr (lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hlt_val) one_pos) hjr)
    have hbd := (blockPos_split_bounds_of_ge cfg hbk hkr t (hsplit k hbk hkr)).1
    have hk1 : (⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩ : Fin N) = j₁ :=
      Fin.ext (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlt_val)))
    have heq₂ : (⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ :
        ClusterBlock N) = ⟨j₁, b.right, hjr⟩ := ClusterBlock.ext hk1 rfl
    rwa [heq₂] at hbd

private lemma block_prefix_avg {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    (b : ClusterBlock N)
    (hsplit : ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t ≤
        blockPos cfg ⟨b.left, k, hlk⟩ t)
    {j₂ : Fin N} (hlj : b.left ≤ j₂) (hjr : j₂ ≤ b.right) :
    blockPos cfg b t ≤ blockPos cfg ⟨b.left, j₂, hlj⟩ t := by
  rcases eq_or_lt_of_le hjr with hright | hlt
  · rw [show (⟨b.left, j₂, hlj⟩ : ClusterBlock N) = b from ClusterBlock.ext rfl hright]
  · exact (blockPos_split_bounds_of_ge cfg hlj hlt t (hsplit j₂ hlj hlt)).2

private lemma chain_head_le_of_mem {N : ℕ} : ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
    bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
    ∀ {B : ClusterBlock N}, B ∈ bs → (bs.head hbs).left ≤ B.left := fun bs hbs hch B hB ↦
  ((chain_mem_iff bs hbs hch B.left).mpr ⟨B, hB, le_rfl, B.le⟩).1

private lemma chain_suffix_avg {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    (P : ℝ → Prop)
    (hconv : ∀ {a b m₁ m₂ : ℝ},
      0 < m₁ → 0 < m₂ → P a → P b → P ((m₁ * a + m₂ * b) / (m₁ + m₂)))
    (hdown : ∀ {a b : ℝ}, a ≤ b → P b → P a) :
    ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
      bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
      (∀ b ∈ bs, ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
        blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t ≤
          blockPos cfg ⟨b.left, k, hlk⟩ t) →
      ∀ {j₁ j₂ : Fin N} (h₁₂ : j₁ ≤ j₂),
        (bs.head hbs).left ≤ j₁ → (∃ B ∈ bs, B.right = j₂) →
        (∀ b ∈ bs, j₁ ≤ b.right → b.right ≤ j₂ → P (blockPos cfg b t)) →
        P (blockPos cfg ⟨j₁, j₂, h₁₂⟩ t)
  | [], hbs, _, _, _, _, _, _, _, _ => absurd rfl hbs
  | [b], _, _, hsplit, j₁, j₂, h₁₂, hhead, ⟨B, hB, hBr⟩, hP => by
    have hbr : b.right = j₂ := (List.mem_singleton.mp hB) ▸ hBr
    subst hbr; simp only [List.head_singleton] at hhead
    exact hdown (block_suffix_avg cfg t b (hsplit b List.mem_cons_self) hhead h₁₂)
      (hP b List.mem_cons_self h₁₂ le_rfl)
  | b :: b' :: rest, _, hch, hsplit, j₁, j₂, h₁₂, hhead, hBj₂, hP => by
    rw [List.isChain_cons_cons] at hch
    have hne_tail : b' :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.head_cons] at hhead
    have hsplit_tail := fun u hu ↦ hsplit u (List.mem_cons_of_mem b hu)
    have hP_tail := fun u hu ↦ hP u (List.mem_cons_of_mem b hu)
    rcases lt_or_ge b.right j₁ with hgt | hle
    · have hb'j₁ : ((b' :: rest).head hne_tail).left ≤ j₁ := by
        simp only [List.head_cons]
        exact Fin.le_def.mpr (by have : b.right.val < j₁.val := hgt; have := hch.1; omega)
      have hBj₂_tail : ∃ B ∈ b' :: rest, B.right = j₂ := by
        rcases hBj₂ with ⟨B, hB, hBr⟩
        exact (List.mem_cons.mp hB).elim (fun hBb ↦ absurd h₁₂ (not_le_of_gt
          (by rw [← hBr, hBb]; exact hgt))) fun hB' ↦ ⟨B, hB', hBr⟩
      exact chain_suffix_avg cfg t P hconv hdown (b' :: rest) hne_tail hch.2 hsplit_tail
        h₁₂ hb'j₁ hBj₂_tail hP_tail
    · have hbr_j₂ : b.right ≤ j₂ := by
        rcases hBj₂ with ⟨B, hB, rfl⟩
        rcases List.mem_cons.mp hB with hBb | hB'
        · exact hBb ▸ le_rfl
        · have h1 := chain_head_le_of_mem (b' :: rest) hne_tail hch.2 hB'
          simp only [List.head_cons] at h1
          exact le_trans (Fin.le_def.mpr (by have := hch.1; omega)) (le_trans h1 B.le)
      have hsuf : P (blockPos cfg ⟨j₁, b.right, hle⟩ t) :=
        hdown (block_suffix_avg cfg t b (hsplit b List.mem_cons_self) hhead hle)
          (hP b List.mem_cons_self hle hbr_j₂)
      rcases eq_or_lt_of_le hbr_j₂ with hbr_eq | hbr_lt
      · subst hbr_eq; exact hsuf
      · have hb'j₂ : b'.left ≤ j₂ :=
          Fin.le_def.mpr (by have : b.right.val < j₂.val := hbr_lt; have := hch.1; omega)
        have hBj₂_tail : ∃ B ∈ b' :: rest, B.right = j₂ := by
          rcases hBj₂ with ⟨B, hB, hBr⟩
          exact (List.mem_cons.mp hB).elim (fun hBb ↦ absurd (by rw [← hBr, hBb]) hbr_lt.ne)
            fun hB' ↦ ⟨B, hB', hBr⟩
        have hP_tail' : ∀ u ∈ b' :: rest, b'.left ≤ u.right → u.right ≤ j₂ →
            P (blockPos cfg u t) := fun u hu h1 h2 ↦
          hP_tail u hu (le_trans hle (Fin.le_def.mpr (by
            have : b'.left.val ≤ u.right.val := h1; have := hch.1; omega))) h2
        have ih := chain_suffix_avg cfg t P hconv hdown (b' :: rest) hne_tail hch.2 hsplit_tail
          hb'j₂ (by simp) hBj₂_tail hP_tail'
        rw [blockPos_split_at_adj cfg hle hbr_lt hch.1 hb'j₂ t]
        exact hconv (blockMass_pos cfg _) (blockMass_pos cfg _) hsuf ih

private lemma chain_prefix_avg {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    (P : ℝ → Prop)
    (hconv : ∀ {a b m₁ m₂ : ℝ},
      0 < m₁ → 0 < m₂ → P a → P b → P ((m₁ * a + m₂ * b) / (m₁ + m₂)))
    (hup : ∀ {a b : ℝ}, a ≤ b → P a → P b) :
    ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
      bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
      (∀ b ∈ bs, ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
        blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t ≤
          blockPos cfg ⟨b.left, k, hlk⟩ t) →
      ∀ {j₁ j₂ : Fin N} (h₁₂ : j₁ ≤ j₂),
        j₂ ≤ (bs.getLast hbs).right → (∃ B ∈ bs, B.left = j₁) →
        (∀ b ∈ bs, j₁ ≤ b.left → b.left ≤ j₂ → P (blockPos cfg b t)) →
        P (blockPos cfg ⟨j₁, j₂, h₁₂⟩ t)
  | [], hbs, _, _, _, _, _, _, _, _ => absurd rfl hbs
  | [b], _, _, hsplit, j₁, j₂, h₁₂, hlast, ⟨B, hB, hBl⟩, hP => by
    have hbl : b.left = j₁ := (List.mem_singleton.mp hB) ▸ hBl
    subst hbl; simp only [List.getLast_singleton] at hlast
    exact hup (block_prefix_avg cfg t b (hsplit b List.mem_cons_self) h₁₂ hlast)
      (hP b List.mem_cons_self le_rfl h₁₂)
  | b :: b' :: rest, _, hch, hsplit, j₁, j₂, h₁₂, hlast, hBj₁, hP => by
    rw [List.isChain_cons_cons] at hch
    have hne_tail : b' :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.getLast_cons hne_tail] at hlast
    have hsplit_tail := fun u hu ↦ hsplit u (List.mem_cons_of_mem b hu)
    have hP_tail := fun u hu ↦ hP u (List.mem_cons_of_mem b hu)
    rcases lt_or_ge b.right j₁ with hgt | hle
    · have hBj₁_tail : ∃ B ∈ b' :: rest, B.left = j₁ := by
        rcases hBj₁ with ⟨B, hB, hBl⟩
        exact (List.mem_cons.mp hB).elim (fun hBb ↦ absurd b.le (not_le_of_gt
          (by rw [← hBl, hBb] at hgt; exact hgt))) fun hB' ↦ ⟨B, hB', hBl⟩
      exact chain_prefix_avg cfg t P hconv hup (b' :: rest) hne_tail hch.2 hsplit_tail
        h₁₂ hlast hBj₁_tail hP_tail
    · have hj₁_eq : j₁ = b.left := by
        rcases hBj₁ with ⟨B, hB, rfl⟩
        rcases List.mem_cons.mp hB with hBb | hB'
        · exact congrArg ClusterBlock.left hBb
        · have h1 := chain_head_le_of_mem (b' :: rest) hne_tail hch.2 hB'
          simp only [List.head_cons] at h1
          have : b.right.val + 1 = b'.left.val := hch.1
          have : b'.left.val ≤ B.left.val := h1; have : B.left.val ≤ b.right.val := hle; omega
      subst hj₁_eq
      have hbP : P (blockPos cfg b t) := hP b List.mem_cons_self le_rfl h₁₂
      rcases le_or_gt j₂ b.right with hj₂_le | hj₂_gt
      · exact hup (block_prefix_avg cfg t b (hsplit b List.mem_cons_self) h₁₂ hj₂_le) hbP
      · have hb'j₂ : b'.left ≤ j₂ :=
          Fin.le_def.mpr (by have : b.right.val < j₂.val := hj₂_gt; have := hch.1; omega)
        have hP_tail' : ∀ u ∈ b' :: rest, b'.left ≤ u.left → u.left ≤ j₂ →
            P (blockPos cfg u t) := fun u hu h1 h2 ↦
          hP_tail u hu (le_trans b.le (Fin.le_def.mpr (by
            have : b'.left.val ≤ u.left.val := h1; have := hch.1; omega))) h2
        have ih := chain_prefix_avg cfg t P hconv hup (b' :: rest) hne_tail hch.2 hsplit_tail
          hb'j₂ hlast ⟨b', List.mem_cons_self, rfl⟩ hP_tail'
        rw [blockPos_split_at_adj cfg b.le hj₂_gt hch.1 hb'j₂ t]
        exact hconv (blockMass_pos cfg _) (blockMass_pos cfg _) hbP ih

private lemma conv_le (M : ℝ) {a b m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : a ≤ M) (hb : b ≤ M) : (m₁ * a + m₂ * b) / (m₁ + m₂) ≤ M :=
  (div_le_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)

private lemma conv_lt (M : ℝ) {a b m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : a < M) (hb : b < M) : (m₁ * a + m₂ * b) / (m₁ + m₂) < M :=
  (div_lt_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)

private lemma conv_ge (M : ℝ) {a b m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : M ≤ a) (hb : M ≤ b) : M ≤ (m₁ * a + m₂ * b) / (m₁ + m₂) :=
  (le_div_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)

private lemma conv_gt (M : ℝ) {a b m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : M < a) (hb : M < b) : M < (m₁ * a + m₂ * b) / (m₁ + m₂) :=
  (lt_div_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)

private lemma chain_pred_right_eq {N : ℕ} :
    ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
      bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
      ∀ B ∈ bs, (bs.head hbs).left < B.left →
        ∃ G ∈ bs, G.right.val + 1 = B.left.val
  | [], hbs, _, _, _, _ => absurd rfl hbs
  | [b], _, _, B, hB, hlt => by
    rw [List.mem_singleton.mp hB] at hlt; simp only [List.head_singleton] at hlt
    exact absurd hlt (lt_irrefl _)
  | b :: b' :: rest, _, hch, B, hB, hlt => by
    rw [List.isChain_cons_cons] at hch
    have hne_tail : b' :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.head_cons] at hlt
    rcases List.mem_cons.mp hB with hBb | hB'
    · rw [hBb] at hlt; exact absurd hlt (lt_irrefl _)
    · have hb'_le : b'.left ≤ B.left := by
        simpa using chain_head_le_of_mem (b' :: rest) hne_tail hch.2 hB'
      rcases eq_or_lt_of_le hb'_le with hbl | hbl_lt
      · exact ⟨b, List.mem_cons_self, by rw [hch.1, hbl]⟩
      · obtain ⟨G, hG, hGr⟩ :=
          chain_pred_right_eq (b' :: rest) hne_tail hch.2 B hB' (by simpa using hbl_lt)
        exact ⟨G, List.mem_cons_of_mem b hG, hGr⟩

private lemma chain_succ_left_eq {N : ℕ} :
    ∀ (bs : List (ClusterBlock N)) (hbs : bs ≠ []),
      bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
      ∀ B ∈ bs, B.right < (bs.getLast hbs).right →
        ∃ H ∈ bs, B.right.val + 1 = H.left.val
  | [], hbs, _, _, _, _ => absurd rfl hbs
  | [b], _, _, B, hB, hlt => by
    rw [List.mem_singleton.mp hB] at hlt; simp only [List.getLast_singleton] at hlt
    exact absurd hlt (lt_irrefl _)
  | b :: b' :: rest, _, hch, B, hB, hlt => by
    rw [List.isChain_cons_cons] at hch
    have hne_tail : b' :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.getLast_cons hne_tail] at hlt
    rcases List.mem_cons.mp hB with hBb | hB'
    · exact ⟨b', List.mem_cons_of_mem b List.mem_cons_self, by rw [hBb, hch.1]⟩
    · obtain ⟨H, hH, hHl⟩ := chain_succ_left_eq (b' :: rest) hne_tail hch.2 B hB' hlt
      exact ⟨H, List.mem_cons_of_mem b hH, hHl⟩

private lemma chain_lt_of_right_lt_left {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (t : ℝ) :
    ∀ bs : List (ClusterBlock N),
      bs.IsChain (fun b₁ b₂ ↦ b₁.right.val + 1 = b₂.left.val) →
      bs.IsChain (fun b₁ b₂ ↦ blockPos cfg b₁ t < blockPos cfg b₂ t) →
      ∀ {b₁ b₂ : ClusterBlock N}, b₁ ∈ bs → b₂ ∈ bs → b₁.right < b₂.left →
        blockPos cfg b₁ t < blockPos cfg b₂ t
  | [], _, _, _, _, hb₁, _, _ => by simp at hb₁
  | [b], _, _, _, _, hb₁, hb₂, hlt => by
    rw [List.mem_singleton.mp hb₁, List.mem_singleton.mp hb₂] at hlt
    exact absurd (lt_of_le_of_lt b.le hlt) (lt_irrefl _)
  | a :: b :: rest, hch₁, hch₂, b₁, b₂, hb₁, hb₂, hlt => by
    rw [List.isChain_cons_cons] at hch₁ hch₂
    have hne_tail : b :: rest ≠ [] := List.cons_ne_nil _ _
    rcases List.mem_cons.mp hb₁ with hb₁a | hb₁' <;>
      rcases List.mem_cons.mp hb₂ with hb₂a | hb₂'
    · rw [hb₁a, hb₂a] at hlt; exact absurd (lt_of_le_of_lt a.le hlt) (lt_irrefl _)
    · rw [hb₁a]
      exact isChain_lt_head (fun x ↦ blockPos cfg x t) a (b :: rest)
        (List.isChain_cons_cons.mpr hch₂) b₂ hb₂'
    · have hb₁_ge : b.left ≤ b₁.left := by
        simpa using chain_head_le_of_mem (b :: rest) hne_tail hch₁.2 hb₁'
      have h1 : a.right.val + 1 = b.left.val := hch₁.1
      have h2 : b.left.val ≤ b₁.left.val := hb₁_ge
      have h3 : b₁.left.val ≤ b₁.right.val := b₁.le
      have h4 : b₁.right.val < b₂.left.val := hlt
      have h5 : a.left.val ≤ a.right.val := a.le; rw [hb₂a] at h4; omega
    · exact chain_lt_of_right_lt_left cfg t (b :: rest) hch₁.2 hch₂.2 hb₁' hb₂' hlt

private lemma exists_block_of_ordConnected {N : ℕ} [NeZero N]
    (cfg : ParticleConfiguration N) {S : Set ℝ} (hconv : S.OrdConnected)
    (hne : ∃ j : Fin N, cfg.pos j ∈ S) :
    ∃ B : ClusterBlock N,
      (∀ j : Fin N, cfg.pos j ∈ S ↔ B.left ≤ j ∧ j ≤ B.right) ∧
      cfg.pos B.left ∈ S ∧ cfg.pos B.right ∈ S := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ cfg.pos j ∈ S)
  obtain ⟨j₀, hj₀⟩ := hne
  have hT_ne : T.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  set a : Fin N := T.min' hT_ne; set b : Fin N := T.max' hT_ne
  have ha_mem : cfg.pos a ∈ S := (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
  have hb_mem : cfg.pos b ∈ S := (Finset.mem_filter.mp (Finset.max'_mem T hT_ne)).2
  refine ⟨⟨a, b, Finset.min'_le T b (Finset.max'_mem T hT_ne)⟩, fun j ↦ ⟨fun hj ↦ ?_,
    fun ⟨haj, hjb⟩ ↦ hconv.out ha_mem hb_mem
      ⟨cfg.strictMono_pos.monotone haj, cfg.strictMono_pos.monotone hjb⟩⟩, ha_mem, hb_mem⟩
  have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  exact ⟨Finset.min'_le T j hjT, Finset.le_max' T j hjT⟩

private lemma left_endpoint_backward_aux {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t) {B : ClusterBlock N}
    (hB : B ∈ (clusterPartitionAt cfg t).blocks) {x : ℝ}
    (hx_gt : cfg.pos B.left < x) (hx_le : x ≤ cfg.pos B.right) :
    ¬ IsGVPLeftEndpoint cfg t x := by
  intro hL; obtain ⟨k, hlk, hkr, hmem₁, hmem₂⟩ := exists_split_Ico_Icc cfg B ⟨hx_gt, hx_le⟩
  let y₂ : ℝ :=
    if hN : B.right.val + 1 < N then cfg.pos ⟨B.right.val + 1, hN⟩ else cfg.pos B.right + 1
  have hx_lt_y₂ : x < y₂ := by
    dsimp [y₂]; split_ifs with hN
    · exact lt_of_le_of_lt hx_le (cfg.strictMono_pos (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
    · linarith
  have hmem₂' : ∀ j : Fin N, cfg.pos j ∈ Set.Ico x y₂ ↔
      (⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩ : Fin N) ≤ j ∧ j ≤ B.right := fun j ↦ by
    rw [← hmem₂ j]; refine and_congr_right fun _ ↦ ⟨fun hj ↦ cfg.strictMono_pos.monotone ?_,
      fun hjr ↦ ?_⟩
    · dsimp [y₂] at hj; split_ifs at hj with hN
      · have : j.val < B.right.val + 1 := cfg.strictMono_pos.lt_iff_lt.mp hj
        exact Fin.le_def.mpr (by omega)
      · have : j.val < N := j.isLt; exact Fin.le_def.mpr (by omega)
    · have : j.val ≤ B.right.val := cfg.strictMono_pos.le_iff_le.mp hjr
      dsimp [y₂]; split_ifs with hN
      · exact cfg.strictMono_pos (Fin.mk_lt_mk.mpr (by omega))
      · exact lt_of_le_of_lt hjr (lt_add_one _)
  have hlt := hL (cfg.pos B.left) y₂ hx_gt hx_lt_y₂
    ((initialMassMeasure_real_pos_iff cfg measurableSet_Ico).mpr
      ⟨B.left, (hmem₁ B.left).mpr ⟨le_rfl, hlk⟩⟩)
    ((initialMassMeasure_real_pos_iff cfg measurableSet_Ico).mpr
      ⟨B.right, (hmem₂' B.right).mpr ⟨hkr, le_rfl⟩⟩)
  rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ico ⟨B.left, k, hlk⟩ hmem₁,
    clusterAvgPos_eq_blockPos cfg t measurableSet_Ico
      ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ hmem₂'] at hlt
  linarith [(stageSplitInv_clusterPartitionAt cfg hγ ht B hB k hlk hkr).1]

private lemma right_endpoint_backward_aux {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t) {B : ClusterBlock N}
    (hB : B ∈ (clusterPartitionAt cfg t).blocks) {x : ℝ}
    (hx_ge : cfg.pos B.left ≤ x) (hx_lt : x < cfg.pos B.right) :
    ¬ IsGVPRightEndpoint cfg t x := by
  intro hR; obtain ⟨k, hlk, hkr, hmem₁, hmem₂⟩ := exists_split_Icc_Ioc cfg B ⟨hx_ge, hx_lt⟩
  let y₁ : ℝ := if h0 : 0 < B.left.val
    then cfg.pos ⟨B.left.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) B.left.isLt⟩
    else cfg.pos B.left - 1
  have hy₁_lt : y₁ < x := by
    dsimp [y₁]; split_ifs with h0
    · exact lt_of_lt_of_le (cfg.strictMono_pos (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 one_pos))) hx_ge
    · linarith
  have hmem₁' : ∀ j : Fin N, cfg.pos j ∈ Set.Ioc y₁ x ↔ B.left ≤ j ∧ j ≤ k := fun j ↦ by
    rw [← hmem₁ j]; refine and_congr_left fun _ ↦ ⟨fun hy ↦ cfg.strictMono_pos.monotone ?_,
      fun hlj ↦ ?_⟩
    · dsimp [y₁] at hy; split_ifs at hy with h0
      · have : B.left.val - 1 < j.val := cfg.strictMono_pos.lt_iff_lt.mp hy
        exact Fin.le_def.mpr (by omega)
      · exact Fin.le_def.mpr (by omega)
    · have : B.left.val ≤ j.val := cfg.strictMono_pos.le_iff_le.mp hlj
      dsimp [y₁]; split_ifs with h0
      · exact cfg.strictMono_pos (Fin.mk_lt_mk.mpr (by omega))
      · exact lt_of_lt_of_le (sub_one_lt _) hlj
  have hlt := hR y₁ (cfg.pos B.right) hy₁_lt hx_lt
    ((initialMassMeasure_real_pos_iff cfg measurableSet_Ioc).mpr
      ⟨B.left, (hmem₁' B.left).mpr ⟨le_rfl, hlk⟩⟩)
    ((initialMassMeasure_real_pos_iff cfg measurableSet_Ioc).mpr
      ⟨B.right, (hmem₂ B.right).mpr ⟨hkr, le_rfl⟩⟩)
  rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ioc ⟨B.left, k, hlk⟩ hmem₁',
    clusterAvgPos_eq_blockPos cfg t measurableSet_Ioc
      ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr B.right.isLt⟩, B.right, hkr⟩ hmem₂] at hlt
  linarith [(stageSplitInv_clusterPartitionAt cfg hγ ht B hB k hlk hkr).1]

/-- Left endpoint characterization `(GVP_{γ_g})` (Theorem 3.1(2)): for `t > 0`, non-increasing
`γ₀`, and `α = cfg.pos i`, `α` is the left endpoint of a cluster in `clusterPartitionAt cfg t`
if and only if `IsGVPLeftEndpoint cfg t α`. -/
theorem gvp_left_endpoint_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t)
    {α : ℝ} (hα : α ∈ Set.range cfg.pos) :
    (∃ B ∈ (clusterPartitionAt cfg t).blocks, cfg.pos B.left = α) ↔
      IsGVPLeftEndpoint cfg t α := by
  rcases hα with ⟨i, rfl⟩; set P := clusterPartitionAt cfg t
  have hch_pos : P.blocks.IsChain (fun b₁ b₂ ↦ blockPos cfg b₁ t < blockPos cfg b₂ t) :=
    (isChain_iff_forall_adjPairs _ _).mpr
      ((StrictlySeparated_def _ _ _).mp (strictlySeparated_clusterPartitionAt cfg ht.le))
  have hsplit : ∀ b ∈ P.blocks, ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t ≤
        blockPos cfg ⟨b.left, k, hlk⟩ t :=
    fun b hb k hlk hkr ↦ (stageSplitInv_clusterPartitionAt cfg hγ ht b hb k hlk hkr).1
  constructor
  · rintro ⟨B, hB, hBl⟩ y₁ y₂ hy₁ hy₂ hpos₁ _
    have hBi : B.left = i := cfg.strictMono_pos.injective hBl; subst hBi
    obtain ⟨j₁, hj₁⟩ := (initialMassMeasure_real_pos_iff cfg measurableSet_Ico).mp hpos₁
    obtain ⟨B₁, hmem₁, _, hB₁r⟩ :=
      exists_block_of_ordConnected cfg Set.ordConnected_Ico ⟨j₁, hj₁⟩
    obtain ⟨B₂, hmem₂, hB₂l, _⟩ :=
      exists_block_of_ordConnected cfg Set.ordConnected_Ico ⟨B.left, le_rfl, hy₂⟩
    have hB₁r_lt : B₁.right < B.left := cfg.strictMono_pos.lt_iff_lt.mp hB₁r.2
    have hpred_val : B₁.right.val + 1 = B.left.val := by
      by_contra hne; have h1 : B₁.right.val < B.left.val := hB₁r_lt
      have hlt_m : B₁.right.val + 1 < B.left.val := by omega
      let m : Fin N := ⟨B₁.right.val + 1, lt_trans hlt_m B.left.isLt⟩
      have hm_le : m.val ≤ B₁.right.val := ((hmem₁ m).mp ⟨le_trans hB₁r.1
        (cfg.strictMono_pos (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).le,
        cfg.strictMono_pos (Fin.mk_lt_mk.mpr hlt_m)⟩).2
      dsimp [m] at hm_le; omega
    obtain ⟨G, hG, hGr⟩ := chain_pred_right_eq P.blocks P.nonempty P.chain_adj B hB
      (by rw [P.head_left]; exact Fin.lt_def.mpr (by dsimp; omega))
    have havg₁ : clusterAvgPos cfg t (Set.Ico y₁ (cfg.pos B.left)) < blockPos cfg B t := by
      rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ico B₁ hmem₁]
      refine chain_suffix_avg cfg t (· < blockPos cfg B t)
        (conv_lt (blockPos cfg B t)) (fun hab hb ↦ lt_of_le_of_lt hab hb)
        P.blocks P.nonempty P.chain_adj hsplit B₁.le
        (by rw [P.head_left]; exact Fin.zero_le _) ⟨G, hG, Fin.ext (by omega)⟩
        fun b hb _ hbr ↦ chain_lt_of_right_lt_left cfg t P.blocks P.chain_adj hch_pos hb hB
          (Fin.lt_def.mpr (by have : b.right.val ≤ B₁.right.val := hbr; omega))
    have hB₂l_eq : B₂.left = B.left :=
      le_antisymm ((hmem₂ B.left).mp ⟨le_rfl, hy₂⟩).1 (cfg.strictMono_pos.le_iff_le.mp hB₂l.1)
    have havg₂ : blockPos cfg B t ≤ clusterAvgPos cfg t (Set.Ico (cfg.pos B.left) y₂) := by
      rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ico B₂ hmem₂]
      refine chain_prefix_avg cfg t (blockPos cfg B t ≤ ·)
        (conv_ge (blockPos cfg B t)) (fun hab ha ↦ le_trans ha hab)
        P.blocks P.nonempty P.chain_adj hsplit B₂.le
        (by rw [P.last_right]; exact Fin.le_def.mpr (Nat.le_sub_one_of_lt B₂.right.isLt))
        ⟨B, hB, hB₂l_eq.symm⟩ fun b hb hbl _ ↦ by
        rcases eq_or_lt_of_le (hB₂l_eq ▸ hbl : B.left ≤ b.left) with hbl_eq | hbl_lt
        · rw [chain_disjoint_blocks P.blocks P.chain_adj hB hb B.left le_rfl B.le
            hbl_eq.ge (hbl_eq ▸ b.le)]
        · have hB_lt_b : B.right < b.left := by
            by_contra hle_r; push Not at hle_r
            exact absurd (congrArg ClusterBlock.left (chain_disjoint_blocks P.blocks P.chain_adj
              hB hb b.left hbl_lt.le hle_r le_rfl b.le)) hbl_lt.ne
          exact le_of_lt
            (chain_lt_of_right_lt_left cfg t P.blocks P.chain_adj hch_pos hB hb hB_lt_b)
    exact lt_of_lt_of_le havg₁ havg₂
  · intro hL; by_contra hno
    set B := P.blockOf i; have hB := P.blockOf_mem_blocks i; have hBi := P.mem_blockOf i
    exact left_endpoint_backward_aux cfg hγ ht hB
      (cfg.strictMono_pos (lt_of_le_of_ne hBi.1 fun heq ↦ hno ⟨B, hB, congrArg cfg.pos heq⟩))
      (cfg.strictMono_pos.monotone hBi.2) hL

/-- Right endpoint characterization `(GVP_{γ_d})` (Theorem 3.1(3)): for `t > 0`, non-increasing
`γ₀`, and `β = cfg.pos i`, `β` is the right endpoint of a cluster in `clusterPartitionAt cfg t`
if and only if `IsGVPRightEndpoint cfg t β`. -/
theorem gvp_right_endpoint_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t)
    {β : ℝ} (hβ : β ∈ Set.range cfg.pos) :
    (∃ B ∈ (clusterPartitionAt cfg t).blocks, cfg.pos B.right = β) ↔
      IsGVPRightEndpoint cfg t β := by
  rcases hβ with ⟨i, rfl⟩; set P := clusterPartitionAt cfg t
  have hch_pos : P.blocks.IsChain (fun b₁ b₂ ↦ blockPos cfg b₁ t < blockPos cfg b₂ t) :=
    (isChain_iff_forall_adjPairs _ _).mpr
      ((StrictlySeparated_def _ _ _).mp (strictlySeparated_clusterPartitionAt cfg ht.le))
  have hsplit : ∀ b ∈ P.blocks, ∀ (k : Fin N) (hlk : b.left ≤ k) (hkr : k < b.right),
      blockPos cfg ⟨⟨k.val + 1, Nat.lt_of_le_of_lt hkr b.right.isLt⟩, b.right, hkr⟩ t ≤
        blockPos cfg ⟨b.left, k, hlk⟩ t :=
    fun b hb k hlk hkr ↦ (stageSplitInv_clusterPartitionAt cfg hγ ht b hb k hlk hkr).1
  constructor
  · rintro ⟨B, hB, hBr⟩ y₁ y₂ hy₁ hy₂ _ hpos₂
    have hBi : B.right = i := cfg.strictMono_pos.injective hBr; subst hBi
    obtain ⟨B₁, hmem₁, _, hB₁r⟩ :=
      exists_block_of_ordConnected cfg Set.ordConnected_Ioc ⟨B.right, hy₁, le_rfl⟩
    obtain ⟨j₂, hj₂⟩ := (initialMassMeasure_real_pos_iff cfg measurableSet_Ioc).mp hpos₂
    obtain ⟨B₂, hmem₂, hB₂l, _⟩ :=
      exists_block_of_ordConnected cfg Set.ordConnected_Ioc ⟨j₂, hj₂⟩
    have hB₁r_eq : B₁.right = B.right :=
      le_antisymm (cfg.strictMono_pos.le_iff_le.mp hB₁r.2) ((hmem₁ B.right).mp ⟨hy₁, le_rfl⟩).2
    have havg₁ : clusterAvgPos cfg t (Set.Ioc y₁ (cfg.pos B.right)) ≤ blockPos cfg B t := by
      rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ioc B₁ hmem₁]
      refine chain_suffix_avg cfg t (· ≤ blockPos cfg B t)
        (conv_le (blockPos cfg B t)) (fun hab hb ↦ le_trans hab hb)
        P.blocks P.nonempty P.chain_adj hsplit B₁.le
        (by rw [P.head_left]; exact Fin.zero_le _) ⟨B, hB, hB₁r_eq.symm⟩
        fun b hb _ hbr ↦ by
        rcases eq_or_lt_of_le (hB₁r_eq ▸ hbr : b.right ≤ B.right) with hbr_eq | hbr_lt
        · rw [chain_disjoint_blocks P.blocks P.chain_adj hb hB B.right
            (hbr_eq ▸ b.le) hbr_eq.ge B.le le_rfl]
        · have hb_lt_B : b.right < B.left := by
            by_contra hle_l; push Not at hle_l
            exact absurd (congrArg ClusterBlock.right (chain_disjoint_blocks P.blocks P.chain_adj
              hb hB b.right b.le le_rfl hle_l hbr_lt.le)) hbr_lt.ne
          exact le_of_lt
            (chain_lt_of_right_lt_left cfg t P.blocks P.chain_adj hch_pos hb hB hb_lt_B)
    have hB_lt_B₂l : B.right < B₂.left := cfg.strictMono_pos.lt_iff_lt.mp hB₂l.1
    have hsucc_val : B.right.val + 1 = B₂.left.val := by
      by_contra hne; have h1 : B.right.val < B₂.left.val := hB_lt_B₂l
      have hlt_m : B.right.val + 1 < B₂.left.val := by omega
      let m : Fin N := ⟨B.right.val + 1, lt_trans hlt_m B₂.left.isLt⟩
      have hm_ge : B₂.left.val ≤ m.val := ((hmem₂ m).mp ⟨cfg.strictMono_pos
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)),
        le_trans (cfg.strictMono_pos (Fin.mk_lt_mk.mpr hlt_m)).le hB₂l.2⟩).1
      dsimp [m] at hm_ge; omega
    have hB_not_last : B.right < (P.blocks.getLast P.nonempty).right := by
      rw [P.last_right]; have : B₂.left.val < N := B₂.left.isLt
      exact Fin.lt_def.mpr (by dsimp; omega)
    obtain ⟨H, hH, hHl⟩ := chain_succ_left_eq P.blocks P.nonempty P.chain_adj B hB hB_not_last
    have havg₂ : blockPos cfg B t < clusterAvgPos cfg t (Set.Ioc (cfg.pos B.right) y₂) := by
      rw [clusterAvgPos_eq_blockPos cfg t measurableSet_Ioc B₂ hmem₂]
      refine chain_prefix_avg cfg t (blockPos cfg B t < ·)
        (conv_gt (blockPos cfg B t)) (fun hab ha ↦ lt_of_lt_of_le ha hab)
        P.blocks P.nonempty P.chain_adj hsplit B₂.le
        (by rw [P.last_right]; exact Fin.le_def.mpr (Nat.le_sub_one_of_lt B₂.right.isLt))
        ⟨H, hH, Fin.ext (by omega)⟩ fun b hb hbl _ ↦
        chain_lt_of_right_lt_left cfg t P.blocks P.chain_adj hch_pos hB hb
          (Fin.lt_def.mpr (by have : B₂.left.val ≤ b.left.val := hbl; omega))
    exact lt_of_le_of_lt havg₁ havg₂
  · intro hR; by_contra hno
    set B := P.blockOf i; have hB := P.blockOf_mem_blocks i; have hBi := P.mem_blockOf i
    exact right_endpoint_backward_aux cfg hγ ht hB (cfg.strictMono_pos.monotone hBi.1)
      (cfg.strictMono_pos (lt_of_le_of_ne hBi.2
        fun heq ↦ hno ⟨B, hB, (congrArg cfg.pos heq).symm⟩)) hR

private lemma left_endpoint_gap_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N) (t : ℝ)
    {r l : Fin N} (hadj : r.val + 1 = l.val) {x : ℝ}
    (hx₁ : cfg.pos r < x) (hx₂ : x < cfg.pos l) :
    IsGVPLeftEndpoint cfg t x ↔ IsGVPLeftEndpoint cfg t (cfg.pos l) := by
  classical
  have hIcoL : ∀ (y₁ : ℝ) (j : Fin N),
      cfg.pos j ∈ Set.Ico y₁ x ↔ cfg.pos j ∈ Set.Ico y₁ (cfg.pos l) := fun _ j ↦
    and_congr_right fun _ ↦ ⟨fun hjx ↦ lt_trans hjx hx₂, fun hjl ↦ by
      have : j.val < l.val := cfg.strictMono_pos.lt_iff_lt.mp hjl
      exact lt_of_le_of_lt (cfg.strictMono_pos.monotone (Fin.le_def.mpr (by omega))) hx₁⟩
  have hIcoR : ∀ (y₂ : ℝ) (j : Fin N),
      cfg.pos j ∈ Set.Ico x y₂ ↔ cfg.pos j ∈ Set.Ico (cfg.pos l) y₂ := fun _ j ↦
    and_congr_left fun _ ↦ ⟨fun hxj ↦ by
      by_contra hnot; push Not at hnot
      have : j.val < l.val := cfg.strictMono_pos.lt_iff_lt.mp hnot
      exact absurd (lt_of_le_of_lt (cfg.strictMono_pos.monotone
        (Fin.le_def.mpr (by omega))) hx₁) (not_lt_of_ge hxj), fun hlj ↦ le_trans hx₂.le hlj⟩
  have heq_real : ∀ {S₁ S₂ : Set ℝ}, MeasurableSet S₁ → MeasurableSet S₂ →
      (∀ j : Fin N, cfg.pos j ∈ S₁ ↔ cfg.pos j ∈ S₂) →
      (initialMassMeasure cfg).real S₁ = (initialMassMeasure cfg).real S₂ := fun h₁ h₂ hi ↦ by
    rw [initialMassMeasure_real_eq cfg h₁, initialMassMeasure_real_eq cfg h₂]
    congr 1; ext j; simp [hi j]
  have heq_avg : ∀ {S₁ S₂ : Set ℝ}, MeasurableSet S₁ → MeasurableSet S₂ →
      (∀ j : Fin N, cfg.pos j ∈ S₁ ↔ cfg.pos j ∈ S₂) →
      clusterAvgPos cfg t S₁ = clusterAvgPos cfg t S₂ := fun h₁ h₂ hi ↦ by
    rw [clusterAvgPos_def, clusterAvgPos_def, setIntegral_initialMassMeasure_eq,
      setIntegral_initialMassMeasure_eq, heq_real h₁ h₂ hi]; congr 2; ext j; simp [hi j]
  constructor
  · intro hx y₁ y₂ hy₁ hy₂ hpos₁ hpos₂; by_cases hxr : y₁ < x
    · have hlt := hx y₁ y₂ hxr (lt_trans hx₂ hy₂)
        (by rwa [heq_real measurableSet_Ico measurableSet_Ico (hIcoL y₁)])
        (by rwa [heq_real measurableSet_Ico measurableSet_Ico (hIcoR y₂)])
      rwa [heq_avg measurableSet_Ico measurableSet_Ico (hIcoL y₁),
        heq_avg measurableSet_Ico measurableSet_Ico (hIcoR y₂)] at hlt
    · exfalso
      obtain ⟨j, hj₁, hj₂⟩ := (initialMassMeasure_real_pos_iff cfg measurableSet_Ico).mp hpos₁
      have : j.val < l.val := cfg.strictMono_pos.lt_iff_lt.mp hj₂
      exact hxr (lt_of_le_of_lt (le_trans hj₁ (cfg.strictMono_pos.monotone
        (Fin.le_def.mpr (by omega)))) hx₁)
  · intro hl y₁ y₂ hy₁ hy₂ hpos₁ hpos₂
    have hp₁ : 0 < (initialMassMeasure cfg).real (Set.Ico y₁ (cfg.pos l)) := by
      rwa [← heq_real measurableSet_Ico measurableSet_Ico (hIcoL y₁)]
    have hp₂ : 0 < (initialMassMeasure cfg).real (Set.Ico (cfg.pos l) y₂) := by
      rwa [← heq_real measurableSet_Ico measurableSet_Ico (hIcoR y₂)]
    obtain ⟨j, hj₁, hj₂⟩ := (initialMassMeasure_real_pos_iff cfg measurableSet_Ico).mp hp₂
    have hlt := hl y₁ y₂ (lt_trans hy₁ hx₂) (lt_of_le_of_lt hj₁ hj₂) hp₁ hp₂
    rwa [← heq_avg measurableSet_Ico measurableSet_Ico (hIcoL y₁),
      ← heq_avg measurableSet_Ico measurableSet_Ico (hIcoR y₂)] at hlt

/-- Full cluster interval characterization (Remark 3.3): for `t > 0`, non-increasing `γ₀`, and
`α ≤ β` in `Set.range cfg.pos`, `[α, β]` is a cluster in `clusterPartitionAt cfg t` if and only
if `α` satisfies `(GVP_{γ_g})`, `β` satisfies `(GVP_{γ_d})`, and no point in `(α, β)` satisfies
either endpoint condition. -/
theorem gvp_cluster_interval_iff {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (hγ : Antitone cfg.accel) {t : ℝ} (ht : 0 < t)
    {α β : ℝ} (hα : α ∈ Set.range cfg.pos) (hβ : β ∈ Set.range cfg.pos) (hαβ : α ≤ β) :
    (∃ B ∈ (clusterPartitionAt cfg t).blocks, cfg.pos B.left = α ∧ cfg.pos B.right = β) ↔
      IsGVPLeftEndpoint cfg t α ∧ IsGVPRightEndpoint cfg t β ∧
        ∀ x ∈ Set.Ioo α β, ¬ IsGVPLeftEndpoint cfg t x ∧ ¬ IsGVPRightEndpoint cfg t x := by
  constructor
  · rintro ⟨B, hB, hBl, hBr⟩
    refine ⟨(gvp_left_endpoint_iff cfg hγ ht hα).mp ⟨B, hB, hBl⟩,
      (gvp_right_endpoint_iff cfg hγ ht hβ).mp ⟨B, hB, hBr⟩, fun x hx ↦ ?_⟩
    rw [← hBl, ← hBr] at hx
    exact ⟨left_endpoint_backward_aux cfg hγ ht hB hx.1 hx.2.le,
      right_endpoint_backward_aux cfg hγ ht hB hx.1.le hx.2⟩
  · rintro ⟨hL, hR, hmid⟩
    obtain ⟨B₁, hB₁, hB₁l⟩ := (gvp_left_endpoint_iff cfg hγ ht hα).mpr hL
    obtain ⟨B₂, hB₂, hB₂r⟩ := (gvp_right_endpoint_iff cfg hγ ht hβ).mpr hR
    rcases eq_or_ne B₁ B₂ with rfl | hne
    · exact ⟨B₁, hB₁, hB₁l, hB₂r⟩
    · exfalso; have hdisj : B₁.right < B₂.left := by
        by_contra hle; push Not at hle
        have h1l : B₁.left ≤ B₂.right :=
          cfg.strictMono_pos.le_iff_le.mp (by rw [hB₁l, hB₂r]; exact hαβ)
        have hm : max B₁.left B₂.left ≤ min B₁.right B₂.right :=
          le_min (max_le B₁.le hle) (max_le h1l B₂.le)
        exact hne (chain_disjoint_blocks (clusterPartitionAt cfg t).blocks
          (clusterPartitionAt cfg t).chain_adj hB₁ hB₂ (max B₁.left B₂.left)
          (le_max_left _ _) (le_trans hm (min_le_left _ _))
          (le_max_right _ _) (le_trans hm (min_le_right _ _)))
      have hB₁_not_last : B₁.right < ((clusterPartitionAt cfg t).blocks.getLast
            (clusterPartitionAt cfg t).nonempty).right := by
        rw [(clusterPartitionAt cfg t).last_right]; have : B₁.right.val < B₂.left.val := hdisj
        have : B₂.left.val ≤ B₂.right.val := B₂.le; have : B₂.right.val < N := B₂.right.isLt
        exact Fin.lt_def.mpr (by dsimp; omega)
      obtain ⟨H, hH, hHl⟩ := chain_succ_left_eq (clusterPartitionAt cfg t).blocks
        (clusterPartitionAt cfg t).nonempty (clusterPartitionAt cfg t).chain_adj
        B₁ hB₁ hB₁_not_last
      have hH_lt : B₁.right < H.left := Fin.lt_def.mpr (by omega)
      have hH_le_B₂ : H.left ≤ B₂.left :=
        Fin.le_def.mpr (by have : B₁.right.val < B₂.left.val := hdisj; omega)
      let x : ℝ := (cfg.pos B₁.right + cfg.pos H.left) / 2
      have hlt_pos := cfg.strictMono_pos hH_lt
      have hx₁ : cfg.pos B₁.right < x := by dsimp [x]; linarith
      have hx₂ : x < cfg.pos H.left := by dsimp [x]; linarith
      have hx_mem : x ∈ Set.Ioo α β := ⟨lt_of_le_of_lt
          (hB₁l ▸ cfg.strictMono_pos.monotone B₁.le) hx₁,
        lt_of_lt_of_le hx₂ (hB₂r ▸ cfg.strictMono_pos.monotone (le_trans hH_le_B₂ B₂.le))⟩
      exact (hmid x hx_mem).1 ((left_endpoint_gap_iff cfg t hHl hx₁ hx₂).mpr
        ((gvp_left_endpoint_iff cfg hγ ht ⟨H.left, rfl⟩).mp ⟨H, hH, rfl⟩))

/-- Specialization to unaccelerated sticky particle dynamics (`γ₀ = 0`): `Antitone cfg.accel`
holds automatically, `evolvedCoord cfg t (cfg.pos j) = cfg.pos j + t * cfg.vel j`, and all
three GVP characterizations hold. -/
theorem gvp_unaccelerated_specialization {N : ℕ} [NeZero N] (cfg : ParticleConfiguration N)
    (h0 : cfg.accel = 0) {t : ℝ} (ht : 0 < t) :
    Antitone cfg.accel ∧
      (∀ j : Fin N, evolvedCoord cfg t (cfg.pos j) = cfg.pos j + t * cfg.vel j) ∧
      (∀ B ∈ (clusterPartitionAt cfg t).blocks,
        ∀ y ∈ Set.Ioc (cfg.pos B.left) (cfg.pos B.right),
          clusterAvgPos cfg t (Set.Icc y (cfg.pos B.right)) ≤
            clusterAvgPos cfg t (Set.Ico (cfg.pos B.left) y)) ∧
      (∀ α ∈ Set.range cfg.pos,
        (∃ B ∈ (clusterPartitionAt cfg t).blocks, cfg.pos B.left = α) ↔
          IsGVPLeftEndpoint cfg t α) ∧
      (∀ β ∈ Set.range cfg.pos,
        (∃ B ∈ (clusterPartitionAt cfg t).blocks, cfg.pos B.right = β) ↔
          IsGVPRightEndpoint cfg t β) := by
  have hγ : Antitone cfg.accel := fun _ _ _ ↦ by simp [h0]
  refine ⟨hγ, fun j ↦ by simp [h0], fun B hB y hy ↦ gvp_split_ineq cfg hγ ht hB hy,
    fun α hα ↦ gvp_left_endpoint_iff cfg hγ ht hα,
    fun β hβ ↦ gvp_right_endpoint_iff cfg hγ ht hβ⟩

/-- Concrete non-vacuity check instantiating `gvp_cluster_interval_iff` on
`threeParticleCascadeConfig` at `t = 1`, where `[0, 1]` is a non-trivial two-particle cluster. -/
theorem threeParticleCascadeConfig_gvp_witness :
    (∃ B ∈ (clusterPartitionAt threeParticleCascadeConfig 1).blocks,
      threeParticleCascadeConfig.pos B.left = 0 ∧
        threeParticleCascadeConfig.pos B.right = 1) ∧
    IsGVPLeftEndpoint threeParticleCascadeConfig 1 0 ∧
    IsGVPRightEndpoint threeParticleCascadeConfig 1 1 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ¬ IsGVPLeftEndpoint threeParticleCascadeConfig 1 x ∧
      ¬ IsGVPRightEndpoint threeParticleCascadeConfig 1 x := by
  classical
  set cfg := threeParticleCascadeConfig
  set t₁ : ℝ := Real.sqrt 6 - 2
  set t₂ : ℝ := (Real.sqrt (29 / 2) - 2) * (2 / 3)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt6_gt2 : 2 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt6_lt3 : Real.sqrt 6 < 3 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt1 : t₁ < 1 := by dsimp [t₁]; linarith
  let B₀ : ClusterBlock 3 := ⟨0, 0, le_rfl⟩; let B₁ : ClusterBlock 3 := ⟨1, 1, le_rfl⟩
  let B₂ : ClusterBlock 3 := ⟨2, 2, le_rfl⟩; let B₀₁ : ClusterBlock 3 := ⟨0, 1, by decide⟩
  have hP₀ : (initialPartition 3).blocks = [B₀, B₁, B₂] := by rw [initialPartition_blocks]; rfl
  have hIcc₀₁ : Finset.Icc B₀₁.left B₀₁.right = {0, 1} := by decide
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  have hmass₀ : blockMass cfg B₀ = 1 / 4 := by rw [blockMass_singleton]; simp [cfg]
  have hmass₁ : blockMass cfg B₁ = 1 / 4 := by rw [blockMass_singleton]; simp [cfg]
  have hmass₂ : blockMass cfg B₂ = 1 / 2 := by rw [blockMass_singleton]; simp [cfg]
  have hacc₀ : blockAccel cfg B₀ = 0 := by rw [blockAccel_singleton]; simp [cfg]
  have hacc₁ : blockAccel cfg B₁ = -1 := by rw [blockAccel_singleton]; simp [cfg]
  have hacc₂ : blockAccel cfg B₂ = -2 := by rw [blockAccel_singleton]; simp [cfg]
  have hvel₀ : blockVel₀ cfg B₀ = 2 := by
    rw [blockVel₀_def, hmass₀, Finset.Icc_self]; simp [cfg, B₀]; norm_num
  have hvel₁ : blockVel₀ cfg B₁ = 0 := by
    rw [blockVel₀_def, hmass₁, Finset.Icc_self]; simp [cfg, B₁]
  have hvel₂ : blockVel₀ cfg B₂ = -1 := by
    rw [blockVel₀_def, hmass₂, Finset.Icc_self]; simp [cfg, B₂]
  have hpos₀ : blockPos₀ cfg B₀ = 0 := by
    rw [blockPos₀_def, hmass₀, Finset.Icc_self]; simp [cfg, B₀]
  have hpos₁ : blockPos₀ cfg B₁ = 1 := by
    rw [blockPos₀_def, hmass₁, Finset.Icc_self]; simp [cfg, B₁]
  have hpos₂ : blockPos₀ cfg B₂ = 4 := by
    rw [blockPos₀_def, hmass₂, Finset.Icc_self]; simp [cfg, B₂]; norm_num
  have hmass₀₁ : blockMass cfg B₀₁ = 1 / 2 := by
    rw [blockMass_def, hIcc₀₁, Finset.sum_pair h01_ne]; simp [cfg]; norm_num
  have hacc₀₁ : blockAccel cfg B₀₁ = -(1 / 2 : ℝ) := by
    rw [blockAccel_def, hmass₀₁, hIcc₀₁, Finset.sum_pair h01_ne]; simp [cfg]; norm_num
  have hvel₀₁ : blockVel₀ cfg B₀₁ = 1 := by
    rw [blockVel₀_def, hmass₀₁, hIcc₀₁, Finset.sum_pair h01_ne]; simp [cfg]; norm_num
  have hpos₀₁ : blockPos₀ cfg B₀₁ = 1 / 2 := by
    rw [blockPos₀_def, hmass₀₁, hIcc₀₁, Finset.sum_pair h01_ne]; simp [cfg]; norm_num
  have hqr : ∀ {a b c r₁ r₂ : ℝ} (d : ℝ), a ≠ 0 → 0 ≤ d → b ^ 2 - 4 * a * c = d →
      (-b - Real.sqrt d) / (2 * a) = r₁ → (-b + Real.sqrt d) / (2 * a) = r₂ →
      quadraticRoots a b c = [r₁, r₂] := fun d ha hd hdisc h₁ h₂ ↦ by
    rw [quadraticRoots_def]; simp only [ha, ↓reduceIte]; rw [hdisc]
    simp only [not_lt.mpr hd, ↓reduceIte]; exact congrArg₂ List.cons h₁ (congrArg (· :: []) h₂)
  have hnext₀ : nextCollisionTime cfg (initialPartition 3) 0 = some t₁ := by
    rw [nextCollisionTime_def, candidateCollisionTimes_def, hP₀]
    simp only [adjPairs_cons_cons, adjPairs_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pairCollisionTimes_def, hacc₀, hacc₁, hacc₂, hvel₀, hvel₁, hvel₂,
      hpos₀, hpos₁, hpos₂]
    have hr1 : quadraticRoots ((1 / 2 : ℝ) * (-1 - 0)) (0 - 2) (1 - 0) =
        [t₁, -2 - Real.sqrt 6] :=
      hqr 6 (by norm_num) (by norm_num) (by norm_num) (by dsimp [t₁]; ring) (by ring)
    have hr2 : quadraticRoots ((1 / 2 : ℝ) * (-2 - -1)) (-1 - 0) (4 - 1) =
        [Real.sqrt 7 - 1, -1 - Real.sqrt 7] :=
      hqr 7 (by norm_num) (by norm_num) (by norm_num) (by ring) (by ring)
    have hsqrt7_gt2 : 2 < Real.sqrt 7 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hr1, hr2]
    simp only [List.filter_cons, decide_eq_true_eq, List.filter_nil, ht₁_pos, ↓reduceIte,
      show ¬ (0 < -2 - Real.sqrt 6) by linarith, show 0 < Real.sqrt 7 - 1 by linarith,
      show ¬ (0 < -1 - Real.sqrt 7) by linarith]
    exact List.min?_eq_some_iff.mpr ⟨List.mem_cons_self, fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl) fun hx' ↦ by
        rw [List.mem_singleton.mp hx']; linarith⟩
  have ht₁_sq : t₁ ^ 2 = 10 - 4 * Real.sqrt 6 := by dsimp [t₁]; linear_combination hsq6
  have hpos01 : blockPos cfg B₀ t₁ = blockPos cfg B₁ t₁ := by
    rw [blockPos_eq cfg B₀ t₁, blockPos_eq cfg B₁ t₁, hpos₀, hvel₀, hacc₀, hpos₁, hvel₁, hacc₁,
      ht₁_sq]; dsimp [t₁]; ring
  have hpos12 : blockPos cfg B₁ t₁ < blockPos cfg B₂ t₁ := by
    rw [blockPos_eq cfg B₁ t₁, blockPos_eq cfg B₂ t₁, hpos₁, hvel₁, hacc₁, hpos₂, hvel₂, hacc₂,
      ht₁_sq]; dsimp [t₁]; linarith
  set P₁ := mergePartition cfg (initialPartition 3) t₁
  have hP₁_len : P₁.blocks.length < (initialPartition 3).blocks.length := by
    by_contra hnot
    have hev0 : evolutionSteps cfg = [(0, initialPartition 3)] := by
      rw [evolutionSteps_def, evolutionStepsAux_eq, hnext₀]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsep0 := ((ValidEvolutionStages_def _ _).mp (evolutionSteps_valid cfg)).2.2
      (evolutionSteps_ne_nil cfg) t₁ (by simp [hev0, ht₁_pos.le])
    simp only [hev0, List.getLast_singleton] at hsep0
    linarith [(StrictlySeparated_def _ _ _).mp hsep0 (B₀, B₁) (by rw [hP₀]; simp)]
  have hev1 : evolutionSteps cfg = (0, initialPartition 3) :: evolutionStepsAux cfg t₁ P₁ := by
    rw [evolutionSteps_def, evolutionStepsAux_eq, hnext₀]
    exact dite_eq_left_iff.mpr fun h ↦ absurd hP₁_len h
  have hhead_aux : ∀ (t : ℝ) (P : ClusterPartition 3),
      ∃ tl, evolutionStepsAux cfg t P = (t, P) :: tl := fun t P ↦ by
    rw [evolutionStepsAux_eq]
    cases nextCollisionTime cfg P t <;> simp only <;> [exact ⟨[], rfl⟩; split_ifs]
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩
  obtain ⟨tl₁, htl₁⟩ := hhead_aux t₁ P₁
  have hsep₁ : StrictlySeparated cfg P₁ t₁ := by
    have hvalid := evolutionSteps_valid cfg
    rw [hev1.trans (congrArg _ htl₁)] at hvalid
    have hvalid1 :=
      (ValidEvolutionStages_def _ _).mp (validStages_tail hvalid (List.cons_ne_nil _ _))
    cases tl₁ with
    | nil => simpa using hvalid1.2.2 (List.cons_ne_nil _ _) t₁ le_rfl
    | cons s₂ _ =>
      have hadj := hvalid1.2.1 ((t₁, P₁), s₂) (by simp)
      exact hadj.2.1 t₁ ⟨le_rfl, hadj.1⟩
  have hP₁_blocks : P₁.blocks = [B₀₁, B₂] := by
    have hbu_ext : ∀ {A : ClusterBlock 3} {g : List (ClusterBlock 3)} (B : ClusterBlock 3)
        (hg : g ≠ []), IsBlockUnion A g → (g.head hg).left = B.left →
        (g.getLast hg).right = B.right → A = B := fun B hg hu hl hr ↦ by
      rcases ((IsBlockUnion_def _ _).mp hu).2.2 hg with ⟨h1, h2⟩
      exact ClusterBlock.ext (hl ▸ h1.symm) (hr ▸ h2.symm)
    obtain ⟨runs, hflat, hfa⟩ := mergePartition_coarsens cfg (initialPartition 3) t₁
    rw [hP₀] at hflat; have hlen := congrArg List.length hflat
    rcases runs with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, rest⟩⟩⟩
    · simp at hflat
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
      rcases List.forall₂_cons_right_iff.mp hfa with ⟨_, _, ⟨_, hp₁⟩, _, _⟩; rw [hflat] at hp₁
      exact absurd ((hp₁ B₀ (by simp)).trans (hp₁ B₂ (by simp)).symm) (hpos01 ▸ hpos12).ne
    · rcases List.forall₂_cons_right_iff.mp hfa with ⟨A₁, _, ⟨hu₁, _⟩, hfa₁, hP₁_eq⟩
      rcases List.forall₂_cons_right_iff.mp hfa₁ with ⟨A₂, _, ⟨hu₂, hp₂⟩, hfa₂, hP₂_eq⟩
      cases hfa₂; rw [IsBlockUnion_def] at hu₁ hu₂
      have := List.length_pos_of_ne_nil hu₁.1; have := List.length_pos_of_ne_nil hu₂.1
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
        List.length_cons, List.length_nil] at hlen
      rcases (by omega : g₁.length = 1 ∨ g₁.length = 2) with hg₁ | hg₁
      · obtain ⟨x₁, rfl⟩ := List.length_eq_one_iff.mp hg₁
        obtain ⟨y₁, y₂, rfl⟩ := List.length_eq_two.mp (by omega : g₂.length = 2)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append,
          List.cons.injEq, and_true] at hflat
        rw [hflat.2.1, hflat.2.2] at hp₂
        exact absurd ((hp₂ B₁ (by simp)).trans (hp₂ B₂ (by simp)).symm) hpos12.ne
      · obtain ⟨x₁, x₂, rfl⟩ := List.length_eq_two.mp hg₁
        obtain ⟨y₁, rfl⟩ := List.length_eq_one_iff.mp (by omega : g₂.length = 1)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append,
          List.cons_append, List.cons.injEq, and_true] at hflat
        have hA₁ := hbu_ext B₀₁ (List.cons_ne_nil _ _) ((IsBlockUnion_def _ _).mpr hu₁)
          (by simp [hflat.1, B₀, B₀₁]) (by simp [hflat.2.1, B₁, B₀₁])
        have hA₂ := hbu_ext B₂ (List.cons_ne_nil _ _) ((IsBlockUnion_def _ _).mpr hu₂)
          (by simp [hflat.2.2, B₂]) (by simp [hflat.2.2, B₂])
        rw [hP₁_eq, hP₂_eq, hA₁, hA₂]
    · rcases List.forall₂_cons_right_iff.mp hfa with ⟨A₁, _, ⟨hu₁, _⟩, hfa₁, hP₁_eq⟩
      rcases List.forall₂_cons_right_iff.mp hfa₁ with ⟨A₂, _, ⟨hu₂, _⟩, hfa₂, hP₂_eq⟩
      rcases List.forall₂_cons_right_iff.mp hfa₂ with ⟨_, _, ⟨hu₃, _⟩, hfa₃, _⟩
      rw [IsBlockUnion_def] at hu₁ hu₂ hu₃; have := List.length_pos_of_ne_nil hu₁.1
      have := List.length_pos_of_ne_nil hu₂.1; have := List.length_pos_of_ne_nil hu₃.1
      rcases rest with _ | ⟨g₄, rs⟩
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
          List.length_cons, List.length_nil] at hlen
        obtain ⟨x₁, rfl⟩ := List.length_eq_one_iff.mp (by omega : g₁.length = 1)
        obtain ⟨y₁, rfl⟩ := List.length_eq_one_iff.mp (by omega : g₂.length = 1)
        obtain ⟨z₁, rfl⟩ := List.length_eq_one_iff.mp (by omega : g₃.length = 1)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append,
          List.cons.injEq, and_true] at hflat
        have hA₁ := hbu_ext B₀ (List.cons_ne_nil _ _) ((IsBlockUnion_def _ _).mpr hu₁)
          (by simp [hflat.1, B₀]) (by simp [hflat.1, B₀])
        have hA₂ := hbu_ext B₁ (List.cons_ne_nil _ _) ((IsBlockUnion_def _ _).mpr hu₂)
          (by simp [hflat.2.1, B₁]) (by simp [hflat.2.1, B₁])
        have hlt01 :=
          (StrictlySeparated_def _ _ _).mp hsep₁ (A₁, A₂) (by rw [hP₁_eq, hP₂_eq]; simp)
        rw [hA₁, hA₂] at hlt01; exact absurd hpos01 hlt01.ne
      · rcases List.forall₂_cons_right_iff.mp hfa₃ with ⟨_, _, ⟨hu₄, _⟩, _, _⟩
        rw [IsBlockUnion_def] at hu₄; have := List.length_pos_of_ne_nil hu₄.1
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          List.length_nil] at hlen
        omega
  have hsqrt29_gt : 7 / 2 < Real.sqrt (29 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht₂_gt1 : 1 < t₂ := by dsimp [t₂]; linarith
  have ht₁_lt_t₂ : t₁ < t₂ := lt_trans ht₁_lt1 ht₂_gt1
  have hnext₁ : nextCollisionTime cfg P₁ t₁ = some t₂ := by
    rw [nextCollisionTime_def, candidateCollisionTimes_def, hP₁_blocks]
    simp only [adjPairs_cons_cons, adjPairs_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pairCollisionTimes_def, hacc₀₁, hacc₂, hvel₀₁, hvel₂, hpos₀₁, hpos₂]
    have hr : quadraticRoots ((1 / 2 : ℝ) * (-2 - -(1 / 2))) (-1 - 1) (4 - 1 / 2) =
        [t₂, -(2 + Real.sqrt (29 / 2)) * (2 / 3)] :=
      hqr (29 / 2) (by norm_num) (by norm_num) (by norm_num) (by dsimp [t₂]; ring) (by ring)
    rw [hr]; have hsqrt29_nn := Real.sqrt_nonneg (29 / 2)
    simp only [List.filter_cons, decide_eq_true_eq, List.filter_nil, ht₁_lt_t₂, ↓reduceIte,
      show ¬ (t₁ < -(2 + Real.sqrt (29 / 2)) * (2 / 3)) by linarith]; rfl
  have hP₁_at_1 : clusterPartitionAt cfg 1 = P₁ := by
    rw [clusterPartitionAt_def]
    have hev_aux : evolutionStepsAux cfg t₁ P₁ =
        if hlt : (mergePartition cfg P₁ t₂).blocks.length < P₁.blocks.length then
          (t₁, P₁) :: evolutionStepsAux cfg t₂ (mergePartition cfg P₁ t₂)
        else [(t₁, P₁)] := by rw [evolutionStepsAux_eq, hnext₁]
    by_cases hlt : (mergePartition cfg P₁ t₂).blocks.length < P₁.blocks.length
    · obtain ⟨tl₂, htl₂⟩ := hhead_aux t₂ (mergePartition cfg P₁ t₂)
      have hev_full : evolutionSteps cfg =
          (0, initialPartition 3) :: (t₁, P₁) :: (t₂, mergePartition cfg P₁ t₂) :: tl₂ := by
        rw [hev1, hev_aux]; simp [hlt, htl₂]
      rw [stageLookup_congr _ hev_full _ (List.cons_ne_nil _ _), stageLookup_cons_cons]
      simp [not_lt.mpr ht₁_lt1.le, stageLookup_cons_cons, ht₂_gt1]
    · have hev_full : evolutionSteps cfg = [(0, initialPartition 3), (t₁, P₁)] := by
        rw [hev1, hev_aux]; simp [hlt]
      rw [stageLookup_congr _ hev_full _ (List.cons_ne_nil _ _), stageLookup_cons_cons]
      simp [not_lt.mpr ht₁_lt1.le]
  have hmem_B₀₁ : B₀₁ ∈ (clusterPartitionAt cfg 1).blocks := by rw [hP₁_at_1, hP₁_blocks]; simp
  have hex : ∃ B ∈ (clusterPartitionAt cfg 1).blocks, cfg.pos B.left = 0 ∧ cfg.pos B.right = 1 :=
    ⟨B₀₁, hmem_B₀₁, by simp [cfg, B₀₁], by simp [cfg, B₀₁]⟩
  exact ⟨hex, (gvp_cluster_interval_iff cfg threeParticleCascadeConfig_antitone_accel zero_lt_one
    (α := 0) (β := 1) ⟨0, by simp [cfg]⟩ ⟨1, by simp [cfg]⟩ zero_le_one).mp hex⟩

end Papers.arxiv_2509_07207
