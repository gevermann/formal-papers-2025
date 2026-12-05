module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04676.Dichotomy

/-!
# Invariant Manifolds, USP, UPP, and Dichotomy Splitting

Formalizes the invariant-manifold theory of Subsection 2.1 of `arXiv:2501.04676v1`:

- Nonautonomous invariant manifolds, fibers, projector image/kernel manifolds, stable
  ($\mathcal{S}$) and unstable ($\mathcal{U}$) manifolds, intersections, sums, and Whitney sums.
- Manifold inclusions $\mathrm{im}\,P \subseteq \mathcal{S}$ and $\ker P \subseteq \mathcal{U}$
  under any dichotomy ($\mu\mathrm{D}$, $\mathrm{N}\mu\mathrm{D}$, or $\mathrm{sN}\mu\mathrm{D}$).
- The Unbounded Solutions Property ($\mathrm{USP}$) and Unique Projector Property ($\mathrm{UPP}$),
  exact manifold splitting $\mathrm{im}\,P = \mathcal{S}$, $\ker P = \mathcal{U}$,
  $\mathcal{S} \oplus \mathcal{U} = \mathbb{Z} \times \mathbb{R}^d$ under $\mathrm{sN}\mu\mathrm{D}$
  plus $\mathrm{USP}$, and automatic satisfaction of $\mathrm{USP}$ and $\mathrm{UPP}$ under
  $\mu\mathrm{D}$ or $\mathrm{N}\mu\mathrm{D}$.

## Main declarations

- **Manifolds and linear fibers**:
  - `Papers.arxiv_2501_04676.IsInvariantManifold`, `Papers.arxiv_2501_04676.manifoldFiber`,
    `Papers.arxiv_2501_04676.manifoldSum`, `Papers.arxiv_2501_04676.IsWhitneySum`.
  - `Papers.arxiv_2501_04676.projectorImageManifold`,
    `Papers.arxiv_2501_04676.projectorKerManifold`,
    `Papers.arxiv_2501_04676.stableManifold`, `Papers.arxiv_2501_04676.unstableManifold`,
    `Papers.arxiv_2501_04676.stableSubmodule`, `Papers.arxiv_2501_04676.unstableSubmodule`.
- **Inclusions, USP, UPP, and splitting**:
  - `Papers.arxiv_2501_04676.projector_manifolds_subset_of_sNmuD`,
    `Papers.arxiv_2501_04676.HasUSP`, `Papers.arxiv_2501_04676.HasUPP`,
    `Papers.arxiv_2501_04676.hasUSP_iff_whitneySum`,
    `Papers.arxiv_2501_04676.upp_and_splitting_of_sNmuD_of_usp`,
    `Papers.arxiv_2501_04676.splitting_and_usp_upp_of_nmuD`,
    `Papers.arxiv_2501_04676.splitting_and_usp_upp_of_muD`.

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Subsection 2.1 (`\label{704}`, and `\label{768}`).
-/

public section

namespace Papers.arxiv_2501_04676

open scoped Matrix.Norms.L2Operator Pointwise

private lemma toEuclideanLin_mul_apply' {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp]

private lemma toEuclideanLin_one_apply' {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma norm_toEuclideanLin_le' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) M) v

/-! ### Invariant manifolds, stable and unstable manifolds, and Whitney sum -/

/-- A subset `W ⊆ ℤ × ℝ^d` is an invariant manifold for `x(k + 1) = A(k) x(k)` if
`(n, ξ) ∈ W` implies `(k, Φ(k, n) ξ) ∈ W` for all `k ∈ ℤ`. -/
def IsInvariantManifold {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (W : Set (ℤ × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ n : ℤ, ∀ ξ : EuclideanSpace ℝ (Fin d), (n, ξ) ∈ W →
    ∀ k : ℤ, (k, Matrix.toEuclideanLin (evolOp A k n) ξ) ∈ W

@[simp, grind =]
lemma isInvariantManifold_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (ℤ × EuclideanSpace ℝ (Fin d))} :
    IsInvariantManifold A W ↔
      ∀ n : ℤ, ∀ ξ : EuclideanSpace ℝ (Fin d), (n, ξ) ∈ W →
        ∀ k : ℤ, (k, Matrix.toEuclideanLin (evolOp A k n) ξ) ∈ W := by rfl

/-- Fiber `W(n) = {ξ ∈ ℝ^d : (n, ξ) ∈ W}` of a subset `W ⊆ ℤ × ℝ^d` over `n ∈ ℤ`. -/
def manifoldFiber {d : ℕ} (W : Set (ℤ × EuclideanSpace ℝ (Fin d))) (n : ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | (n, ξ) ∈ W}

@[simp, grind =]
lemma mem_manifoldFiber_iff {d : ℕ} {W : Set (ℤ × EuclideanSpace ℝ (Fin d))}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ manifoldFiber W n ↔ (n, ξ) ∈ W := by rfl

/-- Fiberwise sum `W + V = {(n, ξ) : ξ ∈ W(n) + V(n)}` of two subsets of `ℤ × ℝ^d`. -/
def manifoldSum {d : ℕ} (W V : Set (ℤ × EuclideanSpace ℝ (Fin d))) :
    Set (ℤ × EuclideanSpace ℝ (Fin d)) :=
  {p | p.2 ∈ manifoldFiber W p.1 + manifoldFiber V p.1}

@[simp, grind =]
lemma mem_manifoldSum_iff {d : ℕ} {W V : Set (ℤ × EuclideanSpace ℝ (Fin d))}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ manifoldSum W V ↔ ξ ∈ manifoldFiber W n + manifoldFiber V n := by rfl

/-- Two subsets `W, V ⊆ ℤ × ℝ^d` form a Whitney sum (`W ⊕ V`) when `W ∩ V = ℤ × {0}`. -/
def IsWhitneySum {d : ℕ} (W V : Set (ℤ × EuclideanSpace ℝ (Fin d))) : Prop :=
  W ∩ V = Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin d))}

@[simp, grind =]
lemma isWhitneySum_iff {d : ℕ} {W V : Set (ℤ × EuclideanSpace ℝ (Fin d))} :
    IsWhitneySum W V ↔ W ∩ V = Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin d))} := by rfl

/-- Invariance of intersection and sum of two invariant manifolds. -/
lemma IsInvariantManifold.inter_and_sum {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {W V : Set (ℤ × EuclideanSpace ℝ (Fin d))}
    (hW : IsInvariantManifold A W) (hV : IsInvariantManifold A V) :
    IsInvariantManifold A (W ∩ V) ∧ IsInvariantManifold A (manifoldSum W V) := by
  refine ⟨fun n ξ h k ↦ ⟨hW n ξ h.1 k, hV n ξ h.2 k⟩, ?_⟩
  intro n ξ hξ k
  rw [mem_manifoldSum_iff] at hξ ⊢
  rcases hξ with ⟨u, hu, v, hv, rfl⟩
  refine ⟨Matrix.toEuclideanLin (evolOp A k n) u, hW n u hu k,
    Matrix.toEuclideanLin (evolOp A k n) v, hV n v hv k, ?_⟩
  dsimp only
  rw [← map_add]

/-- Image manifold `im P = {(n, ξ) : ξ ∈ im P(n)}` of a matrix family `P`. -/
def projectorImageManifold {d : ℕ} (P : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    Set (ℤ × EuclideanSpace ℝ (Fin d)) :=
  {p | p.2 ∈ LinearMap.range (Matrix.toEuclideanLin (P p.1))}

/-- Kernel manifold `ker P = {(n, ξ) : ξ ∈ ker P(n)}` of a matrix family `P`. -/
def projectorKerManifold {d : ℕ} (P : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    Set (ℤ × EuclideanSpace ℝ (Fin d)) :=
  {p | p.2 ∈ LinearMap.ker (Matrix.toEuclideanLin (P p.1))}

@[simp, grind =]
lemma mem_projectorImageManifold_iff {d : ℕ} {P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ projectorImageManifold P ↔
      ξ ∈ LinearMap.range (Matrix.toEuclideanLin (P n)) := by rfl

@[simp, grind =]
lemma mem_projectorKerManifold_iff {d : ℕ} {P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ projectorKerManifold P ↔
      ξ ∈ LinearMap.ker (Matrix.toEuclideanLin (P n)) := by rfl

/-- For nonsingular `A` and invariant projector `P`, `im P` and `ker P` are invariant manifolds. -/
theorem isInvariantManifold_projectorImage_and_ker {d : ℕ}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i : ℤ, IsUnit (A i))
    (hP : IsInvariantProjector A P) :
    IsInvariantManifold A (projectorImageManifold P) ∧
      IsInvariantManifold A (projectorKerManifold P) := by
  constructor
  · intro n ξ hξ k
    rw [mem_projectorImageManifold_iff] at hξ ⊢
    rcases hξ with ⟨u, rfl⟩
    refine ⟨Matrix.toEuclideanLin (evolOp A k n) u, ?_⟩
    rw [← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply', hP.comm_evolOp hA k n]
  · intro n ξ hξ k
    rw [mem_projectorKerManifold_iff, LinearMap.mem_ker] at hξ ⊢
    rw [← toEuclideanLin_mul_apply', hP.comm_evolOp hA k n, toEuclideanLin_mul_apply', hξ,
      map_zero]

/-- Stable manifold `S = {(n, ξ) : sup_{k ≥ 0} ‖Φ(k, n) ξ‖ < +∞}` of `x(k + 1) = A(k) x(k)`. -/
def stableManifold {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    Set (ℤ × EuclideanSpace ℝ (Fin d)) :=
  {p | Bornology.IsBounded
    (Set.range fun k : {k : ℤ // 0 ≤ k} ↦ Matrix.toEuclideanLin (evolOp A k.1 p.1) p.2)}

@[simp, grind =]
lemma mem_stableManifold_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ stableManifold A ↔
      Bornology.IsBounded
        (Set.range fun k : {k : ℤ // 0 ≤ k} ↦ Matrix.toEuclideanLin (evolOp A k.1 n) ξ) := by rfl

/-- Unstable manifold `U` of `x(k + 1) = A(k) x(k)`, consisting of pairs `(n, ξ)` admitting a
two-sided solution `x` with `x(n) = ξ` bounded on `ℤ⁻ = {k ∈ ℤ : k ≤ 0}` (coinciding with
`sup_{k ≤ 0} ‖Φ(k, n) ξ‖ < +∞` whenever `A` is nonsingular). -/
def unstableManifold {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    Set (ℤ × EuclideanSpace ℝ (Fin d)) :=
  {p | ∃ x : ℤ → EuclideanSpace ℝ (Fin d), IsSolution A x ∧ x p.1 = p.2 ∧
    Bornology.IsBounded (Set.range fun k : {k : ℤ // k ≤ 0} ↦ x k.1)}

@[simp, grind =]
lemma mem_unstableManifold_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ unstableManifold A ↔
      ∃ x : ℤ → EuclideanSpace ℝ (Fin d), IsSolution A x ∧ x n = ξ ∧
        Bornology.IsBounded (Set.range fun k : {k : ℤ // k ≤ 0} ↦ x k.1) := by rfl

/-- Characterization of `stableManifold A` via a forward norm bound on `fwdEvol A k n` for
`max 0 n ≤ k`. -/
lemma mem_stableManifold_iff_fwdEvol_bdd {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ stableManifold A ↔
      ∃ C : ℝ, ∀ k : ℤ, max 0 n ≤ k →
        ‖Matrix.toEuclideanLin (fwdEvol A k n) ξ‖ ≤ C := by
  rw [mem_stableManifold_iff, Metric.isBounded_range_iff]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + ‖Matrix.toEuclideanLin (evolOp A 0 n) ξ‖, fun k hk ↦ ?_⟩
    have hk0 : 0 ≤ k := le_trans (le_max_left 0 n) hk
    have hnk : n ≤ k := le_trans (le_max_right 0 n) hk
    have hd := hB ⟨k, hk0⟩ ⟨0, le_rfl⟩
    rw [evolOp_of_le A hnk, dist_eq_norm] at hd
    have htri := norm_sub_norm_le
      (Matrix.toEuclideanLin (fwdEvol A k n) ξ) (Matrix.toEuclideanLin (evolOp A 0 n) ξ)
    linarith
  · rintro ⟨C, hC⟩
    let Sfin : Finset ℤ := Finset.Icc 0 (max 0 n)
    have hne : Sfin.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 0 n⟩⟩
    let Mfin : ℝ := Sfin.sup' hne fun j ↦ ‖Matrix.toEuclideanLin (evolOp A j n) ξ‖
    let M : ℝ := max (max C 0) Mfin
    have hbd : ∀ k : {k : ℤ // 0 ≤ k}, ‖Matrix.toEuclideanLin (evolOp A k.1 n) ξ‖ ≤ M := by
      rintro ⟨k, hk0⟩
      rcases le_total k (max 0 n) with hle | hge
      · have hmem : k ∈ Sfin := Finset.mem_Icc.mpr ⟨hk0, hle⟩
        exact le_trans (Finset.le_sup' (fun j ↦ ‖Matrix.toEuclideanLin (evolOp A j n) ξ‖) hmem)
          (le_max_right _ _)
      · rw [evolOp_of_le A (le_trans (le_max_right 0 n) hge)]
        exact le_trans (hC k hge) (le_trans (le_max_left C 0) (le_max_left _ _))
    refine ⟨2 * M, fun i j ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖Matrix.toEuclideanLin (evolOp A i.1 n) ξ -
            Matrix.toEuclideanLin (evolOp A j.1 n) ξ‖
        ≤ ‖Matrix.toEuclideanLin (evolOp A i.1 n) ξ‖ +
            ‖Matrix.toEuclideanLin (evolOp A j.1 n) ξ‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbd i) (hbd j)
      _ = 2 * M := by ring

/-- When `A` is nonsingular, `unstableManifold A` coincides with
`{(n, ξ) : sup_{k ≤ 0} ‖Φ(k, n) ξ‖ < +∞}`. -/
theorem mem_unstableManifold_iff_of_isUnit {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i : ℤ, IsUnit (A i)) {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    (n, ξ) ∈ unstableManifold A ↔
      Bornology.IsBounded
        (Set.range fun k : {k : ℤ // k ≤ 0} ↦ Matrix.toEuclideanLin (evolOp A k.1 n) ξ) := by
  rw [mem_unstableManifold_iff]
  constructor
  · rintro ⟨x, hx, rfl, hbdd⟩
    have heq : (fun k : {k : ℤ // k ≤ 0} ↦ Matrix.toEuclideanLin (evolOp A k.1 n) (x n)) =
        fun k : {k : ℤ // k ≤ 0} ↦ x k.1 := by
      funext k
      exact (hx.eq_evolOp hA k.1 n).symm
    rw [heq]
    exact hbdd
  · intro hbdd
    exact ⟨fun k ↦ Matrix.toEuclideanLin (evolOp A k n) ξ, isSolution_evolOp hA n ξ,
      by simp, hbdd⟩

/-- For nonsingular `A`, both `stableManifold A` and `unstableManifold A` are invariant
manifolds. -/
theorem isInvariantManifold_stable_and_unstable {d : ℕ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i : ℤ, IsUnit (A i)) :
    IsInvariantManifold A (stableManifold A) ∧ IsInvariantManifold A (unstableManifold A) := by
  constructor
  · intro n ξ hξ m
    rw [mem_stableManifold_iff] at hξ ⊢
    have heq : (fun k : {k : ℤ // 0 ≤ k} ↦
        Matrix.toEuclideanLin (evolOp A k.1 m) (Matrix.toEuclideanLin (evolOp A m n) ξ)) =
        fun k : {k : ℤ // 0 ≤ k} ↦ Matrix.toEuclideanLin (evolOp A k.1 n) ξ := by
      funext k
      rw [← toEuclideanLin_mul_apply', evolOp_comp hA]
    rw [heq]
    exact hξ
  · intro n ξ hξ m
    rw [mem_unstableManifold_iff] at hξ ⊢
    rcases hξ with ⟨x, hx, rfl, hbdd⟩
    exact ⟨x, hx, hx.eq_evolOp hA m n, hbdd⟩

/-- Linear subspace fiber of `stableManifold A` at time `n`. -/
def stableSubmodule {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := manifoldFiber (stableManifold A) n
  zero_mem' := by
    rw [mem_manifoldFiber_iff, mem_stableManifold_iff_fwdEvol_bdd]
    exact ⟨0, fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    rw [mem_manifoldFiber_iff, mem_stableManifold_iff_fwdEvol_bdd] at hu hv ⊢
    obtain ⟨Cu, hCu⟩ := hu
    obtain ⟨Cv, hCv⟩ := hv
    refine ⟨Cu + Cv, fun k hk ↦ ?_⟩
    rw [map_add]
    exact le_trans (norm_add_le _ _) (add_le_add (hCu k hk) (hCv k hk))
  smul_mem' c {u} hu := by
    rw [mem_manifoldFiber_iff, mem_stableManifold_iff_fwdEvol_bdd] at hu ⊢
    obtain ⟨Cu, hCu⟩ := hu
    refine ⟨|c| * Cu, fun k hk ↦ ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCu k hk) (abs_nonneg c)

/-- Linear subspace fiber of `unstableManifold A` at time `n`. -/
def unstableSubmodule {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := manifoldFiber (unstableManifold A) n
  zero_mem' := by
    rw [mem_manifoldFiber_iff, mem_unstableManifold_iff]
    refine ⟨0, isSolution_zero A, rfl, ?_⟩
    rw [Metric.isBounded_range_iff]
    exact ⟨0, fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    rw [mem_manifoldFiber_iff, mem_unstableManifold_iff] at hu hv ⊢
    rcases hu with ⟨xu, hxu, rfl, hbu⟩
    rcases hv with ⟨xv, hxv, rfl, hbv⟩
    refine ⟨xu + xv, hxu.add hxv, rfl, ?_⟩
    rw [Metric.isBounded_range_iff] at hbu hbv ⊢
    obtain ⟨Bu, hBu⟩ := hbu
    obtain ⟨Bv, hBv⟩ := hbv
    refine ⟨Bu + Bv, fun i j ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hBu i j
    have h2 := hBv i j
    rw [dist_eq_norm] at h1 h2
    have hsub : (xu + xv) i.1 - (xu + xv) j.1 = (xu i.1 - xu j.1) + (xv i.1 - xv j.1) := by
      simp only [Pi.add_apply]
      abel
    rw [hsub]
    exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
  smul_mem' c {u} hu := by
    rw [mem_manifoldFiber_iff, mem_unstableManifold_iff] at hu ⊢
    rcases hu with ⟨xu, hxu, rfl, hbu⟩
    refine ⟨c • xu, hxu.smul c, rfl, ?_⟩
    rw [Metric.isBounded_range_iff] at hbu ⊢
    obtain ⟨Bu, hBu⟩ := hbu
    refine ⟨|c| * Bu, fun i j ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hBu i j
    rw [dist_eq_norm] at h1
    have hsub : (c • xu) i.1 - (c • xu) j.1 = c • (xu i.1 - xu j.1) := by
      simp only [Pi.smul_apply, smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

@[simp, grind =]
lemma mem_stableSubmodule_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ stableSubmodule A n ↔ (n, ξ) ∈ stableManifold A := by rfl

@[simp, grind =]
lemma mem_unstableSubmodule_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {n : ℤ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ unstableSubmodule A n ↔ (n, ξ) ∈ unstableManifold A := by rfl

/-! ### Manifold inclusions, USP, UPP, and exact dichotomy splitting -/

/-- Under any slow nonuniform `μ`-dichotomy (and hence also under `μD` or `NμD`) with invariant
projector `P`, `im P ⊆ S` and `ker P ⊆ U`. -/
theorem projector_manifolds_subset_of_sNmuD {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsSNMuDProj μ A P) :
    projectorImageManifold P ⊆ stableManifold A ∧
      projectorKerManifold P ⊆ unstableManifold A := by
  rw [admitsSNMuDProj_iff] at h
  rcases h with ⟨α, β, θ, ν, hD⟩
  rw [admitsSNMuDWith_iff] at hD
  rcases hD with ⟨hα, hβ, _, _, K, hB⟩
  rw [hasDichotomyBounds_iff] at hB
  rcases hB with ⟨hP, hK, hfwd, hbwd⟩
  constructor
  · rintro ⟨n, ξ⟩ hξ
    rw [mem_projectorImageManifold_iff] at hξ
    rcases hξ with ⟨u, rfl⟩
    rw [mem_stableManifold_iff_fwdEvol_bdd]
    have hfix : Matrix.toEuclideanLin (P n) (Matrix.toEuclideanLin (P n) u) =
        Matrix.toEuclideanLin (P n) u := by
      rw [← toEuclideanLin_mul_apply', hP.idem n]
    refine ⟨K * (μ n) ^ (intSign n * θ) * ‖Matrix.toEuclideanLin (P n) u‖, fun k hk ↦ ?_⟩
    have hnk : n ≤ k := le_trans (le_max_right 0 n) hk
    conv_lhs => rw [← hfix, ← toEuclideanLin_mul_apply']
    have h1 := norm_toEuclideanLin_le' (fwdEvol A k n * P n) (Matrix.toEuclideanLin (P n) u)
    have h2 := hfwd k n hnk
    have hrpow : (μ k / μ n) ^ α ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hα.le
    have h3 : K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) ≤
        K * (μ n) ^ (intSign n * θ) := by
      have hpos : 0 ≤ (μ n) ^ (intSign n * θ) := Real.rpow_nonneg (μ.nonneg n) _
      calc K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)
          ≤ K * 1 * (μ n) ^ (intSign n * θ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by linarith)) hpos
        _ = K * (μ n) ^ (intSign n * θ) := by ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 h3) (norm_nonneg _))
  · rintro ⟨n, ξ⟩ hξ
    rw [mem_projectorKerManifold_iff, LinearMap.mem_ker] at hξ
    have hsub_ξ : Matrix.toEuclideanLin (1 - P n) ξ = ξ := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply', hξ, sub_zero]
    let x : ℤ → EuclideanSpace ℝ (Fin d) := fun k ↦
      if n ≤ k then Matrix.toEuclideanLin (fwdEvol A k n) ξ
      else Matrix.toEuclideanLin (bwdComplEvol A P k n) ξ
    have hx_sol : IsSolution A x := by
      rw [isSolution_iff]
      intro k
      dsimp only [x]
      by_cases hnk : n ≤ k
      · have hnk1 : n ≤ k + 1 := by omega
        simp only [hnk, hnk1, ↓reduceIte, fwdEvol_add_one_left A hnk, toEuclideanLin_mul_apply']
      · by_cases hnk1 : n ≤ k + 1
        · have hkn : k + 1 = n := by omega
          simp only [hnk, hnk1, ↓reduceIte]
          rw [hkn, fwdEvol_self, toEuclideanLin_one_apply', ← toEuclideanLin_mul_apply',
            ← fwdEvol_add_one A k, hkn, hP.fwdEvol_mul_bwdComplEvol (by omega), hsub_ξ]
        · have hlt : k < n := by omega
          simp only [hnk, hnk1, ↓reduceIte, ← toEuclideanLin_mul_apply',
            hP.step_mul_bwdComplEvol hlt]
    have hx_n : x n = ξ := by simp [x]
    rw [mem_unstableManifold_iff]
    refine ⟨x, hx_sol, hx_n, ?_⟩
    rw [Metric.isBounded_range_iff]
    let Sfin : Finset ℤ := Finset.Icc (min 0 n) 0
    have hne : Sfin.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨min_le_left 0 n, le_rfl⟩⟩
    let Mfin : ℝ := Sfin.sup' hne fun j ↦ ‖x j‖
    let Cbwd : ℝ := K * (μ n) ^ (intSign n * ν) * ‖ξ‖
    let M : ℝ := max (max Cbwd 0) Mfin
    have hbd : ∀ k : {k : ℤ // k ≤ 0}, ‖x k.1‖ ≤ M := by
      rintro ⟨k, hk0⟩
      by_cases hkn : k < min 0 n
      · have hk_lt_n : k < n := lt_of_lt_of_le hkn (min_le_right 0 n)
        have hnot : ¬ (n ≤ k) := not_le.mpr hk_lt_n
        have hx_eq : x k = Matrix.toEuclideanLin (bwdComplEvol A P k n) ξ := by simp [x, hnot]
        rw [hx_eq]
        have h1 := norm_toEuclideanLin_le' (bwdComplEvol A P k n) ξ
        have h2 := hbwd k n hk_lt_n.le
        have hrpow : (μ k / μ n) ^ β ≤ 1 := by
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n)
              (μ.div_le_one_of_ge hk_lt_n.le) hβ.le
        have h3 : K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν) ≤
            K * (μ n) ^ (intSign n * ν) := by
          have hpos : 0 ≤ (μ n) ^ (intSign n * ν) := Real.rpow_nonneg (μ.nonneg n) _
          calc K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)
              ≤ K * 1 * (μ n) ^ (intSign n * ν) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by linarith)) hpos
            _ = K * (μ n) ^ (intSign n * ν) := by ring
        have h4 : ‖Matrix.toEuclideanLin (bwdComplEvol A P k n) ξ‖ ≤ Cbwd :=
          le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 h3) (norm_nonneg _))
        exact le_trans h4 (le_trans (le_max_left Cbwd 0) (le_max_left _ _))
      · have hge : min 0 n ≤ k := not_lt.mp hkn
        have hmem : k ∈ Sfin := Finset.mem_Icc.mpr ⟨hge, hk0⟩
        exact le_trans (Finset.le_sup' (fun j ↦ ‖x j‖) hmem) (le_max_right _ _)
    refine ⟨2 * M, fun i j ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖x i.1 - x j.1‖ ≤ ‖x i.1‖ + ‖x j.1‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbd i) (hbd j)
      _ = 2 * M := by ring

/-- System `x(k + 1) = A(k) x(k)` has the Unbounded Solutions Property (`USP`) if every bounded
two-sided solution on `ℤ` is identically zero. -/
def HasUSP {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ x : ℤ → EuclideanSpace ℝ (Fin d),
    IsSolution A x → Bornology.IsBounded (Set.range x) → x = 0

@[simp, grind =]
lemma hasUSP_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasUSP A ↔ ∀ x : ℤ → EuclideanSpace ℝ (Fin d),
      IsSolution A x → Bornology.IsBounded (Set.range x) → x = 0 := by rfl

/-- System `x(k + 1) = A(k) x(k)` has the Unique Projector Property (`UPP`) with respect to `μ`
if there exists at most one invariant projector with which it admits a dichotomy (`μD`, `NμD`,
or `sNμD`). -/
def HasUPP {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
    AdmitsSNMuDProj μ A P → AdmitsSNMuDProj μ A Q → P = Q

@[simp, grind =]
lemma hasUPP_iff {d : ℕ} {μ : DiscreteGrowthRate} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasUPP μ A ↔ ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
      AdmitsSNMuDProj μ A P → AdmitsSNMuDProj μ A Q → P = Q := by rfl

/-- Admitting `μD`, `NμD`, or `sNμD` with projector `P` is equivalent to admitting `sNμD` with
projector `P`. -/
@[grind =]
lemma admitsMuD_or_nmuD_or_sNmuD_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    (AdmitsMuDProj μ A P ∨ AdmitsNMuDProj μ A P ∨ AdmitsSNMuDProj μ A P) ↔
      AdmitsSNMuDProj μ A P :=
  ⟨fun h ↦ h.elim (fun h1 ↦ h1.to_admitsNMuDProj.to_admitsSNMuDProj)
    (fun h2 ↦ h2.elim (fun h3 ↦ h3.to_admitsSNMuDProj) id),
   fun h ↦ Or.inr (Or.inr h)⟩

/-- Equivalence between `HasUSP A` and trivial intersection `S ∩ U = ℤ × {0}`. -/
theorem hasUSP_iff_whitneySum {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasUSP A ↔ IsWhitneySum (stableManifold A) (unstableManifold A) := by
  rw [isWhitneySum_iff]
  constructor
  · intro husp
    ext ⟨n, ξ⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨hS, hU⟩
      rw [mem_unstableManifold_iff] at hU
      rcases hU with ⟨x, hx, rfl, hbwd⟩
      rw [mem_stableManifold_iff_fwdEvol_bdd] at hS
      obtain ⟨Cs, hCs⟩ := hS
      rw [Metric.isBounded_range_iff] at hbwd
      obtain ⟨Bb, hBb⟩ := hbwd
      have hx_bdd : Bornology.IsBounded (Set.range x) := by
        rw [Metric.isBounded_range_iff]
        let Sfin : Finset ℤ := Finset.Icc 0 (max 0 n)
        have hne : Sfin.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 0 n⟩⟩
        let Mfin : ℝ := Sfin.sup' hne fun j ↦ ‖x j‖
        let M : ℝ := max (max (max Cs 0) (Bb + ‖x 0‖)) Mfin
        have hbd : ∀ k : ℤ, ‖x k‖ ≤ M := by
          intro k
          rcases le_or_gt k 0 with hk0 | hk0
          · have hd := hBb ⟨k, hk0⟩ ⟨0, le_rfl⟩
            rw [dist_eq_norm] at hd
            have htri := norm_sub_norm_le (x k) (x 0)
            have hle : ‖x k‖ ≤ Bb + ‖x 0‖ := by linarith
            exact le_trans hle (le_trans (le_max_right _ _) (le_max_left _ _))
          · rcases le_total k (max 0 n) with hle | hge
            · have hmem : k ∈ Sfin := Finset.mem_Icc.mpr ⟨hk0.le, hle⟩
              exact le_trans (Finset.le_sup' (fun j ↦ ‖x j‖) hmem) (le_max_right _ _)
            · rw [hx.eq_fwdEvol (le_trans (le_max_right 0 n) hge)]
              exact le_trans (hCs k hge)
                (le_trans (le_max_left Cs 0) (le_trans (le_max_left _ _) (le_max_left _ _)))
        refine ⟨2 * M, fun i j ↦ ?_⟩
        rw [dist_eq_norm]
        calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbd i) (hbd j)
          _ = 2 * M := by ring
      have hx0 := husp x hx hx_bdd
      simp [hx0]
    · rintro rfl
      exact ⟨(stableSubmodule A n).zero_mem, (unstableSubmodule A n).zero_mem⟩
  · intro hW x hx hbdd
    rw [Metric.isBounded_range_iff] at hbdd
    obtain ⟨B, hB⟩ := hbdd
    funext n
    have hmem : (n, x n) ∈ stableManifold A ∩ unstableManifold A := by
      refine ⟨?_, ?_⟩
      · rw [mem_stableManifold_iff_fwdEvol_bdd]
        refine ⟨B + ‖x 0‖, fun k hk ↦ ?_⟩
        rw [← hx.eq_fwdEvol (le_trans (le_max_right 0 n) hk)]
        have hd := hB k 0
        rw [dist_eq_norm] at hd
        linarith [norm_sub_norm_le (x k) (x 0)]
      · rw [mem_unstableManifold_iff]
        refine ⟨x, hx, rfl, ?_⟩
        rw [Metric.isBounded_range_iff]
        exact ⟨B, fun i j ↦ hB i.1 j.1⟩
    rw [hW] at hmem
    exact Set.mem_singleton_iff.mp hmem.2

/-- Unconditional slow-dichotomy splitting under `USP`: if `x(k + 1) = A(k) x(k)` admits `sNμD`
with projector `P` and satisfies `USP`, then `im P = S`, `ker P = U`, `S ⊕ U = ℤ × ℝ^d`, and
the system satisfies `UPP` (without assuming any auxiliary projector conjecture). -/
theorem upp_and_splitting_of_sNmuD_of_usp {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hD : AdmitsSNMuDProj μ A P) (hUSP : HasUSP A) :
    projectorImageManifold P = stableManifold A ∧
      projectorKerManifold P = unstableManifold A ∧
      IsWhitneySum (stableManifold A) (unstableManifold A) ∧
      manifoldSum (stableManifold A) (unstableManifold A) = Set.univ ∧
      HasUPP μ A := by
  have hW : IsWhitneySum (stableManifold A) (unstableManifold A) :=
    hasUSP_iff_whitneySum.mp hUSP
  have hW_eq := isWhitneySum_iff.mp hW
  have hsplit : ∀ {Q : ℤ → Matrix (Fin d) (Fin d) ℝ}, AdmitsSNMuDProj μ A Q →
      projectorImageManifold Q = stableManifold A ∧
        projectorKerManifold Q = unstableManifold A := by
    intro Q hQ
    have hQ_proj := hQ.isInvariantProjector
    obtain ⟨hIm, hKer⟩ := projector_manifolds_subset_of_sNmuD hQ
    refine ⟨Set.Subset.antisymm hIm ?_, Set.Subset.antisymm hKer ?_⟩
    · rintro ⟨n, ξ⟩ hS
      have hξ1_im : (n, Matrix.toEuclideanLin (Q n) ξ) ∈ projectorImageManifold Q :=
        ⟨ξ, rfl⟩
      have hξ2_ker : (n, Matrix.toEuclideanLin (1 - Q n) ξ) ∈ projectorKerManifold Q := by
        rw [mem_projectorKerManifold_iff, LinearMap.mem_ker, ← toEuclideanLin_mul_apply',
          mul_sub, mul_one, hQ_proj.idem n, sub_self, map_zero, LinearMap.zero_apply]
      have hdiff : Matrix.toEuclideanLin (1 - Q n) ξ = ξ - Matrix.toEuclideanLin (Q n) ξ := by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply']
      have hξ2_S : (n, Matrix.toEuclideanLin (1 - Q n) ξ) ∈ stableManifold A := by
        rw [hdiff]
        exact (stableSubmodule A n).sub_mem hS (hIm hξ1_im)
      have hξ2_inter : (n, Matrix.toEuclideanLin (1 - Q n) ξ) ∈
          stableManifold A ∩ unstableManifold A := ⟨hξ2_S, hKer hξ2_ker⟩
      rw [hW_eq] at hξ2_inter
      have hzero : Matrix.toEuclideanLin (1 - Q n) ξ = 0 :=
        Set.mem_singleton_iff.mp hξ2_inter.2
      rw [hdiff, sub_eq_zero] at hzero
      rw [hzero]
      exact hξ1_im
    · rintro ⟨n, ξ⟩ hU
      have hξ1_im : (n, Matrix.toEuclideanLin (Q n) ξ) ∈ projectorImageManifold Q :=
        ⟨ξ, rfl⟩
      have hξ2_ker : (n, Matrix.toEuclideanLin (1 - Q n) ξ) ∈ projectorKerManifold Q := by
        rw [mem_projectorKerManifold_iff, LinearMap.mem_ker, ← toEuclideanLin_mul_apply',
          mul_sub, mul_one, hQ_proj.idem n, sub_self, map_zero, LinearMap.zero_apply]
      have hdiff : Matrix.toEuclideanLin (Q n) ξ = ξ - Matrix.toEuclideanLin (1 - Q n) ξ := by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply', sub_sub_cancel]
      have hξ1_U : (n, Matrix.toEuclideanLin (Q n) ξ) ∈ unstableManifold A := by
        rw [hdiff]
        exact (unstableSubmodule A n).sub_mem hU (hKer hξ2_ker)
      have hξ1_inter : (n, Matrix.toEuclideanLin (Q n) ξ) ∈
          stableManifold A ∩ unstableManifold A := ⟨hIm hξ1_im, hξ1_U⟩
      rw [hW_eq] at hξ1_inter
      have hzero : Matrix.toEuclideanLin (Q n) ξ = 0 :=
        Set.mem_singleton_iff.mp hξ1_inter.2
      rw [mem_projectorKerManifold_iff, LinearMap.mem_ker]
      exact hzero
  obtain ⟨hImP, hKerP⟩ := hsplit hD
  have hP_proj := hD.isInvariantProjector
  have hSum : manifoldSum (stableManifold A) (unstableManifold A) = Set.univ := by
    ext ⟨n, ξ⟩
    simp only [mem_manifoldSum_iff, Set.mem_univ, iff_true]
    refine ⟨Matrix.toEuclideanLin (P n) ξ, ?_, Matrix.toEuclideanLin (1 - P n) ξ, ?_, ?_⟩
    · rw [mem_manifoldFiber_iff, ← hImP, mem_projectorImageManifold_iff]
      exact ⟨ξ, rfl⟩
    · rw [mem_manifoldFiber_iff, ← hKerP, mem_projectorKerManifold_iff, LinearMap.mem_ker,
        ← toEuclideanLin_mul_apply', mul_sub, mul_one, hP_proj.idem n, sub_self, map_zero,
        LinearMap.zero_apply]
    · dsimp only
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply', add_sub_cancel]
  have hUPP : HasUPP μ A := by
    intro Q₁ Q₂ hQ₁ hQ₂
    obtain ⟨hIm₁, hKer₁⟩ := hsplit hQ₁
    obtain ⟨hIm₂, hKer₂⟩ := hsplit hQ₂
    ext n : 1
    refine eq_of_idem_of_range_eq_of_ker_eq (hQ₁.isInvariantProjector.idem n)
      (hQ₂.isInvariantProjector.idem n) ?_ ?_
    · ext v
      have h12 : projectorImageManifold Q₁ = projectorImageManifold Q₂ :=
        hIm₁.trans hIm₂.symm
      exact Set.ext_iff.mp h12 (n, v)
    · ext v
      have h12 : projectorKerManifold Q₁ = projectorKerManifold Q₂ :=
        hKer₁.trans hKer₂.symm
      exact Set.ext_iff.mp h12 (n, v)
  exact ⟨hImP, hKerP, hW, hSum, hUPP⟩

/-- If `x(k + 1) = A(k) x(k)` admits a nonuniform `μ`-dichotomy (`NμD`) with projector `P`, then
`im P = S`, `ker P = U`, `S ⊕ U = ℤ × ℝ^d`, and the system satisfies both `USP` and `UPP`. -/
theorem splitting_and_usp_upp_of_nmuD {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsNMuDProj μ A P) :
    projectorImageManifold P = stableManifold A ∧
      projectorKerManifold P = unstableManifold A ∧
      IsWhitneySum (stableManifold A) (unstableManifold A) ∧
      manifoldSum (stableManifold A) (unstableManifold A) = Set.univ ∧
      HasUSP A ∧ HasUPP μ A := by
  have hUSP : HasUSP A := by
    have h' := h
    rw [admitsNMuDProj_iff] at h'
    rcases h' with ⟨α, β, θ, ν, hD⟩
    rw [admitsNMuDWith_iff] at hD
    rcases hD with ⟨_, _, _, _, hαθ, hβν, K, hBounds⟩
    rw [hasDichotomyBounds_iff] at hBounds
    rcases hBounds with ⟨hP, hK, hfwd, hbwd⟩
    intro x hx hbdd
    rw [Metric.isBounded_range_iff] at hbdd
    obtain ⟨B, hB⟩ := hbdd
    let c : ℝ := B + ‖x 0‖ + 1
    have hx_le : ∀ k : ℤ, ‖x k‖ ≤ c := fun k ↦ by
      have hd := hB k 0
      rw [dist_eq_norm] at hd
      have htri := norm_sub_norm_le (x k) (x 0)
      dsimp only [c]
      linarith
    funext n
    have hξ1_zero : Matrix.toEuclideanLin (P n) (x n) = 0 := by
      rw [← norm_eq_zero]
      refine μ.eq_zero_of_le_mul_rpow_pos_atBot (C := K * c * (μ n) ^ α)
        (norm_nonneg _) (neg_pos.mpr hαθ) (min (-1) n) fun k hk ↦ ?_
      have hk_neg : k < 0 := lt_of_le_of_lt (le_trans hk (min_le_left (-1) n)) (by omega)
      have hkn : k ≤ n := le_trans hk (min_le_right (-1) n)
      have hid : Matrix.toEuclideanLin (P n) (x n) =
          Matrix.toEuclideanLin (fwdEvol A n k * P k) (x k) := by
        rw [hx.eq_fwdEvol hkn, ← toEuclideanLin_mul_apply', hP.comm_fwdEvol hkn,
          toEuclideanLin_mul_apply']
      rw [hid]
      have h1 := norm_toEuclideanLin_le' (fwdEvol A n k * P k) (x k)
      have h2 := hfwd n k hkn
      have hexp : (μ n / μ k) ^ α * (μ k) ^ (intSign k * θ) =
          (μ n) ^ α * (μ k) ^ (-(α + θ)) := by
        rw [intSign_of_neg hk_neg, Real.div_rpow (μ.nonneg n) (μ.nonneg k),
          div_eq_mul_inv, mul_assoc, ← Real.rpow_neg (μ.nonneg k),
          ← Real.rpow_add (μ.pos k)]
        congr 2
        ring
      calc ‖Matrix.toEuclideanLin (fwdEvol A n k * P k) (x k)‖
          ≤ (K * (μ n / μ k) ^ α * (μ k) ^ (intSign k * θ)) * c :=
            le_trans h1 (mul_le_mul h2 (hx_le k) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg n k) _))
                (Real.rpow_nonneg (μ.nonneg k) _)))
        _ = (K * c * (μ n) ^ α) * (μ k) ^ (-(α + θ)) := by
            rw [mul_assoc K, hexp]
            ring
    have hξ2_zero : Matrix.toEuclideanLin (1 - P n) (x n) = 0 := by
      rw [← norm_eq_zero]
      refine μ.eq_zero_of_le_mul_rpow_neg_atTop (C := K * c * (μ n) ^ β)
        (norm_nonneg _) hβν (max 1 n) fun k hk ↦ ?_
      have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 n) hk)
      have hnk : n ≤ k := le_trans (le_max_right 1 n) hk
      have hid : Matrix.toEuclideanLin (1 - P n) (x n) =
          Matrix.toEuclideanLin (bwdComplEvol A P n k) (x k) := by
        rw [hx.eq_fwdEvol hnk, ← toEuclideanLin_mul_apply',
          ← hP.bwdComplEvol_mul_sub hnk]
        have hcomm_sub : (1 - P k) * fwdEvol A k n = fwdEvol A k n * (1 - P n) := by
          rw [sub_mul, one_mul, mul_sub, mul_one, hP.comm_fwdEvol hnk]
        rw [mul_assoc, hcomm_sub, ← mul_assoc, hP.bwdComplEvol_mul_fwdEvol_sub hnk]
      rw [hid]
      have h1 := norm_toEuclideanLin_le' (bwdComplEvol A P n k) (x k)
      have h2 := hbwd n k hnk
      have hexp : (μ n / μ k) ^ β * (μ k) ^ (intSign k * ν) =
          (μ n) ^ β * (μ k) ^ (-(β - ν)) := by
        rw [intSign_of_pos hk_pos, one_mul, Real.div_rpow (μ.nonneg n) (μ.nonneg k),
          div_eq_mul_inv, mul_assoc, ← Real.rpow_neg (μ.nonneg k),
          ← Real.rpow_add (μ.pos k)]
        congr 2
        ring
      calc ‖Matrix.toEuclideanLin (bwdComplEvol A P n k) (x k)‖
          ≤ (K * (μ n / μ k) ^ β * (μ k) ^ (intSign k * ν)) * c :=
            le_trans h1 (mul_le_mul h2 (hx_le k) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg n k) _))
                (Real.rpow_nonneg (μ.nonneg k) _)))
        _ = (K * c * (μ n) ^ β) * (μ k) ^ (-(β - ν)) := by
            rw [mul_assoc K, hexp]
            ring
    have hsum : x n = Matrix.toEuclideanLin (P n) (x n) +
        Matrix.toEuclideanLin (1 - P n) (x n) := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply', add_sub_cancel]
    rw [hsum, hξ1_zero, hξ2_zero, add_zero]
    simp
  obtain ⟨hIm, hKer, hW, hSum, hUPP⟩ :=
    upp_and_splitting_of_sNmuD_of_usp h.to_admitsSNMuDProj hUSP
  exact ⟨hIm, hKer, hW, hSum, hUSP, hUPP⟩

/-- Uniform-dichotomy (`μD`) specialization of `splitting_and_usp_upp_of_nmuD`. -/
theorem splitting_and_usp_upp_of_muD {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsMuDProj μ A P) :
    projectorImageManifold P = stableManifold A ∧
      projectorKerManifold P = unstableManifold A ∧
      IsWhitneySum (stableManifold A) (unstableManifold A) ∧
      manifoldSum (stableManifold A) (unstableManifold A) = Set.univ ∧
      HasUSP A ∧ HasUPP μ A :=
  splitting_and_usp_upp_of_nmuD h.to_admitsNMuDProj

/-! ### Scalar helper lemmas for $1 \times 1$ difference systems -/

/-- If a nonzero sequence `X : ℤ → ℝ` satisfies `X (n + 1) = a n * X n`, then
`evolOp (scalarSystem a) k n = scalarSystem (fun _ ↦ X k / X n) 0`. -/
lemma evolOp_scalarSystem_of_fundamental {a X : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n ≠ 0) (hX_ne : ∀ n : ℤ, X n ≠ 0)
    (hstep : ∀ n : ℤ, X (n + 1) = a n * X n) (k n : ℤ) :
    evolOp (scalarSystem a) k n = scalarSystem (fun _ ↦ X k / X n) 0 := by
  have hA_unit : ∀ i : ℤ, IsUnit (scalarSystem a i) := fun i ↦ isUnit_scalarSystem (ha i)
  have hX_unit : ∀ i : ℤ, IsUnit (scalarSystem X i) := fun i ↦ isUnit_scalarSystem (hX_ne i)
  have hX_mat : ∀ i : ℤ, scalarSystem X (i + 1) = scalarSystem a i * scalarSystem X i := by
    intro i
    rw [scalarSystem_apply, scalarSystem_apply, scalarSystem_apply, Matrix.diagonal_mul_diagonal]
    congr 1
    ext _
    exact hstep i
  rw [evolOp_eq_mul_inv_of_fundamental hA_unit hX_mat hX_unit k n,
    scalarSystem_inv (hX_ne n), scalarSystem_apply, scalarSystem_apply, scalarSystem_apply,
    Matrix.diagonal_mul_diagonal]
  ext i j
  simp [div_eq_mul_inv]

/-- Norm of `evolOp (scalarSystem a) k n` in terms of a positive scalar fundamental solution `X`. -/
lemma norm_evolOp_scalarSystem_of_fundamental {a X : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n ≠ 0) (hX_pos : ∀ n : ℤ, 0 < X n)
    (hstep : ∀ n : ℤ, X (n + 1) = a n * X n) (k n : ℤ) :
    ‖evolOp (scalarSystem a) k n‖ = X k / X n := by
  rw [evolOp_scalarSystem_of_fundamental ha (fun m ↦ (hX_pos m).ne') hstep k n,
    norm_scalarSystem, abs_of_pos (div_pos (hX_pos k) (hX_pos n))]

/-- Any scalar system admitting a bounded nonzero two-sided solution violates `HasUSP`. -/
lemma not_hasUSP_scalarSystem_of_bounded {a X : ℤ → ℝ}
    (hX_ne : X 0 ≠ 0) (hstep : ∀ n : ℤ, X (n + 1) = a n * X n)
    {C : ℝ} (hbdd : ∀ n : ℤ, |X n| ≤ C) :
    ¬ HasUSP (scalarSystem a) := by
  intro husp
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_eq_of_L2]
  let x : ℤ → EuclideanSpace ℝ (Fin 1) := fun n ↦ (X n) • e₀
  have hx_sol : IsSolution (scalarSystem a) x := by
    rw [isSolution_iff]
    intro k
    dsimp only [x]
    rw [toEuclideanLin_scalarSystem_apply, hstep k, mul_smul]
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    rw [Metric.isBounded_range_iff]
    refine ⟨2 * max C 0, fun i j ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm : ∀ m : ℤ, ‖x m‖ ≤ max C 0 := by
      intro m
      rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      exact le_trans (hbdd m) (le_max_left C 0)
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ ≤ max C 0 + max C 0 := add_le_add (hnorm i) (hnorm j)
      _ = 2 * max C 0 := by ring
  have hx0 := congrFun (husp x hx_sol hx_bdd) 0
  have hnorm0 : ‖x 0‖ = 0 := by rw [hx0, Pi.zero_apply, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_eq_zero] at hnorm0
  exact hX_ne hnorm0

end Papers.arxiv_2501_04676
