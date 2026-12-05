module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Hypercylinders, Horizontal/Vertical Slabs, and Devaney–Nitecki Radius

This module formalizes the Euclidean phase-space splittings, compact topological disks and
hypercubes, horizontal disks/slices/slabs and vertical slabs, and Devaney–Nitecki parameter
identities of Jizhou Li, Keisuke Fujioka, and Akira Shudo, *Paperfolding Structures as Templates
for Horseshoes in Multidimensional Hénon Maps* (`arXiv:2509.08251v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.vec1`, `Papers.arxiv_2509_08251.vec2`,
  `Papers.arxiv_2509_08251.vec3`, `Papers.arxiv_2509_08251.vec4`,
  `Papers.arxiv_2509_08251.split2_1_1`, `Papers.arxiv_2509_08251.split3_2_1`,
  `Papers.arxiv_2509_08251.split4_2_2`, `Papers.arxiv_2509_08251.split4_3_1`: Euclidean
  coordinate constructors and horizontal/vertical phase-space homeomorphisms.
* `Papers.arxiv_2509_08251.IsTopologicalDisk`, `Papers.arxiv_2509_08251.hypercube`,
  `Papers.arxiv_2509_08251.hypercylinder`: compact Euclidean disks, coordinate hypercubes, and
  product hypercylinders $R = I^u \times I^s$.
* `Papers.arxiv_2509_08251.horizontalDisk`, `Papers.arxiv_2509_08251.IsHorizontalSlice`,
  `Papers.arxiv_2509_08251.IsHorizontalSlab`, `Papers.arxiv_2509_08251.IsVerticalSlab`,
  `Papers.arxiv_2509_08251.HasDisjointHorizontalSlices`: horizontal disks, slices, Hausdorff
  continuous horizontal/vertical slabs, and $N$-slice horseshoe crossing predicates.
* `Papers.arxiv_2509_08251.devaneyThreshold`, `Papers.arxiv_2509_08251.devaneyRadius`,
  `Papers.arxiv_2509_08251.devaney_radicand_bounds`: Devaney–Nitecki parameter threshold
  $5 + 2\sqrt{5}$ and fundamental radius $1 + \sqrt{1 + a}$.

## Source correspondence

* Hypercylinder and Definitions (`\label{Horizontal disk definition}`, Horizontal Slab, Vertical
  Slab):
  `Paperfolding.tex:120-183`.
* Devaney–Nitecki threshold and hypercube half-width:
  `Paperfolding.tex:491-508`, `609`, `761-769`, `1140`, `1456-1458`.

## Formalization notes

None in this definitions module; see `Papers/arxiv_2509_08251/README.md` (`## Formalization Notes`)
for formalization notes on downstream statements.
-/

public section

namespace Papers.arxiv_2509_08251

open Function Metric Set

/-! ### Euclidean Coordinate Builders and Phase-Space Splittings -/

/-- Coordinate projection $p \mapsto p_i$ on $\mathbb{R}^d$ is continuous. -/
theorem continuous_coord {d : ℕ} (i : Fin d) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) ↦ p i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous

/-- One-dimensional Euclidean vector $(x) \in \mathbb{R}^1$. -/
noncomputable def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x]

@[simp, grind =]
theorem vec1_zero (x : ℝ) : vec1 x 0 = x := by
  simp [vec1]

theorem ext_fin1 {p q : EuclideanSpace ℝ (Fin 1)} (h0 : p 0 = q 0) : p = q := by
  ext i; fin_cases i; exact h0

@[simp]
theorem vec1_eta (p : EuclideanSpace ℝ (Fin 1)) : vec1 (p 0) = p :=
  ext_fin1 (vec1_zero (p 0))

theorem continuous_vec1 {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun a ↦ vec1 (f a)) := by
  refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i; simpa using hf

/-- Two-dimensional Euclidean vector $(x, y) \in \mathbb{R}^2$. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp, grind =]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by
  simp [vec2]

@[simp, grind =]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by
  simp [vec2]

theorem ext_fin2 {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

@[simp]
theorem vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p :=
  ext_fin2 (vec2_zero _ _) (vec2_one _ _)

theorem continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ vec2 (f a) (g a)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Three-dimensional Euclidean vector $(x, y, z) \in \mathbb{R}^3$. -/
noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp, grind =]
theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by
  simp [vec3]

@[simp, grind =]
theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by
  simp [vec3]

@[simp, grind =]
theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by
  simp [vec3]

theorem ext_fin3 {p q : EuclideanSpace ℝ (Fin 3)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

@[simp]
theorem vec3_eta (p : EuclideanSpace ℝ (Fin 3)) : vec3 (p 0) (p 1) (p 2) = p :=
  ext_fin3 (vec3_zero _ _ _) (vec3_one _ _ _) (vec3_two _ _ _)

theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ vec3 (f a) (g a) (h a)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hh

/-- Four-dimensional Euclidean vector $(x, y, z, w) \in \mathbb{R}^4$. -/
noncomputable def vec4 (x y z w : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![x, y, z, w]

@[simp, grind =]
theorem vec4_zero (x y z w : ℝ) : vec4 x y z w 0 = x := by
  simp [vec4]

@[simp, grind =]
theorem vec4_one (x y z w : ℝ) : vec4 x y z w 1 = y := by
  simp [vec4]

@[simp, grind =]
theorem vec4_two (x y z w : ℝ) : vec4 x y z w 2 = z := by
  simp [vec4]

@[simp, grind =]
theorem vec4_three (x y z w : ℝ) : vec4 x y z w 3 = w := by
  simp [vec4]

theorem ext_fin4 {p q : EuclideanSpace ℝ (Fin 4)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) : p = q := by
  ext i; fin_cases i <;> assumption

@[simp]
theorem vec4_eta (p : EuclideanSpace ℝ (Fin 4)) : vec4 (p 0) (p 1) (p 2) (p 3) = p :=
  ext_fin4 (vec4_zero _ _ _ _) (vec4_one _ _ _ _) (vec4_two _ _ _ _) (vec4_three _ _ _ _)

theorem continuous_vec4 {X : Type*} [TopologicalSpace X] {f g h k : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    Continuous (fun a ↦ vec4 (f a) (g a) (h a) (k a)) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hh
  · simpa using hk

/-- Canonical homeomorphism $\mathbb{R}^2 \simeq_t \mathbb{R}^1 \times \mathbb{R}^1$. -/
noncomputable def split2_1_1 :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) where
  toFun p := (vec1 (p 0), vec1 (p 1))
  invFun q := vec2 (q.1 0) (q.2 0)
  left_inv p := by simp
  right_inv q := by rcases q with ⟨u, s⟩; exact Prod.ext (vec1_eta u) (vec1_eta s)
  continuous_toFun :=
    (continuous_vec1 (continuous_coord 0)).prodMk (continuous_vec1 (continuous_coord 1))
  continuous_invFun :=
    continuous_vec2 ((continuous_coord 0).comp continuous_fst)
      ((continuous_coord 0).comp continuous_snd)

@[simp]
theorem split2_1_1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    split2_1_1 p = (vec1 (p 0), vec1 (p 1)) := by rfl

@[simp]
theorem split2_1_1_symm_apply (q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    split2_1_1.symm q = vec2 (q.1 0) (q.2 0) := by rfl

/-- Canonical homeomorphism $\mathbb{R}^3 \simeq_t \mathbb{R}^2 \times \mathbb{R}^1$ splitting
$(x, y, z)$ into horizontal $(x, y)$ and vertical $z$. -/
noncomputable def split3_2_1 :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) where
  toFun p := (vec2 (p 0) (p 1), vec1 (p 2))
  invFun q := vec3 (q.1 0) (q.1 1) (q.2 0)
  left_inv p := by simp
  right_inv q := by rcases q with ⟨u, s⟩; exact Prod.ext (vec2_eta u) (vec1_eta s)
  continuous_toFun :=
    (continuous_vec2 (continuous_coord 0) (continuous_coord 1)).prodMk
      (continuous_vec1 (continuous_coord 2))
  continuous_invFun :=
    continuous_vec3 ((continuous_coord 0).comp continuous_fst)
      ((continuous_coord 1).comp continuous_fst)
      ((continuous_coord 0).comp continuous_snd)

@[simp]
theorem split3_2_1_apply (p : EuclideanSpace ℝ (Fin 3)) :
    split3_2_1 p = (vec2 (p 0) (p 1), vec1 (p 2)) := by rfl

@[simp]
theorem split3_2_1_symm_apply (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    split3_2_1.symm q = vec3 (q.1 0) (q.1 1) (q.2 0) := by rfl

/-- Canonical homeomorphism $\mathbb{R}^4 \simeq_t \mathbb{R}^2 \times \mathbb{R}^2$ splitting
$(x, y, z, w)$ into horizontal $(x, y)$ and vertical $(z, w)$. -/
noncomputable def split4_2_2 :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) where
  toFun p := (vec2 (p 0) (p 1), vec2 (p 2) (p 3))
  invFun q := vec4 (q.1 0) (q.1 1) (q.2 0) (q.2 1)
  left_inv p := by simp
  right_inv q := by rcases q with ⟨u, s⟩; exact Prod.ext (vec2_eta u) (vec2_eta s)
  continuous_toFun :=
    (continuous_vec2 (continuous_coord 0) (continuous_coord 1)).prodMk
      (continuous_vec2 (continuous_coord 2) (continuous_coord 3))
  continuous_invFun :=
    continuous_vec4 ((continuous_coord 0).comp continuous_fst)
      ((continuous_coord 1).comp continuous_fst)
      ((continuous_coord 0).comp continuous_snd)
      ((continuous_coord 1).comp continuous_snd)

@[simp]
theorem split4_2_2_apply (p : EuclideanSpace ℝ (Fin 4)) :
    split4_2_2 p = (vec2 (p 0) (p 1), vec2 (p 2) (p 3)) := by rfl

@[simp]
theorem split4_2_2_symm_apply (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    split4_2_2.symm q = vec4 (q.1 0) (q.1 1) (q.2 0) (q.2 1) := by rfl

/-- Canonical homeomorphism $\mathbb{R}^4 \simeq_t \mathbb{R}^3 \times \mathbb{R}^1$ splitting
$(x, y, z, w)$ into horizontal $(x, y, z)$ and vertical $w$. -/
noncomputable def split4_3_1 :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) where
  toFun p := (vec3 (p 0) (p 1) (p 2), vec1 (p 3))
  invFun q := vec4 (q.1 0) (q.1 1) (q.1 2) (q.2 0)
  left_inv p := by simp
  right_inv q := by rcases q with ⟨u, s⟩; exact Prod.ext (vec3_eta u) (vec1_eta s)
  continuous_toFun :=
    (continuous_vec3 (continuous_coord 0) (continuous_coord 1) (continuous_coord 2)).prodMk
      (continuous_vec1 (continuous_coord 3))
  continuous_invFun :=
    continuous_vec4 ((continuous_coord 0).comp continuous_fst)
      ((continuous_coord 1).comp continuous_fst)
      ((continuous_coord 2).comp continuous_fst)
      ((continuous_coord 0).comp continuous_snd)

@[simp]
theorem split4_3_1_apply (p : EuclideanSpace ℝ (Fin 4)) :
    split4_3_1 p = (vec3 (p 0) (p 1) (p 2), vec1 (p 3)) := by rfl

@[simp]
theorem split4_3_1_symm_apply (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
    split4_3_1.symm q = vec4 (q.1 0) (q.1 1) (q.1 2) (q.2 0) := by rfl

/-! ### Compact Euclidean Disks, Hypercubes, and Hypercylinders -/

/-- A subset $K \subseteq \mathbb{R}^d$ is a compact $d$-dimensional topological disk if it is
homeomorphic to the closed unit Euclidean ball $\overline{B}_d(0, 1) \subseteq \mathbb{R}^d$. -/
def IsTopologicalDisk (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Nonempty (K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

@[simp, grind =]
theorem isTopologicalDisk_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsTopologicalDisk d K ↔ Nonempty (K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rfl

/-- Every compact $d$-dimensional topological disk in $\mathbb{R}^d$ is compact. -/
theorem IsTopologicalDisk.isCompact {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsTopologicalDisk d K) : IsCompact K := by
  obtain ⟨e⟩ := hK
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace K := e.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- Every compact $d$-dimensional topological disk in $\mathbb{R}^d$ is nonempty. -/
theorem IsTopologicalDisk.nonempty {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsTopologicalDisk d K) : K.Nonempty := by
  obtain ⟨e⟩ := hK
  exact ⟨(e.symm ⟨0, mem_closedBall_self zero_le_one⟩).1, (e.symm _).2⟩

/-- Every compact $d$-dimensional topological disk in $\mathbb{R}^d$ is connected. -/
theorem IsTopologicalDisk.isConnected {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsTopologicalDisk d K) : IsConnected K := by
  obtain ⟨e⟩ := hK
  have : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isConnected_iff_connectedSpace.mp
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall _ _).isPreconnected⟩
  have hrange : range ((Subtype.val : K → _) ∘ e.symm) = K := by
    ext x
    simp only [mem_range, comp_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e.symm y).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  rw [← hrange]
  exact isConnected_range (continuous_subtype_val.comp e.symm.continuous)

/-- Axis-aligned closed hypercube $[-r, r]^d \subseteq \mathbb{R}^d$. -/
def hypercube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| ≤ r}

theorem hypercube_def (d : ℕ) (r : ℝ) :
    hypercube d r = {x | ∀ i : Fin d, |x i| ≤ r} := by rfl

@[simp, grind =]
theorem mem_hypercube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercube d r ↔ ∀ i : Fin d, |x i| ≤ r := by rfl

/-- Every coordinate hypercube $[-r, r]^d$ is convex. -/
theorem convex_hypercube (d : ℕ) (r : ℝ) : Convex ℝ (hypercube d r) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i|
      ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = r := by linear_combination r * hab

/-- Every coordinate hypercube $[-r, r]^d$ is compact. -/
theorem isCompact_hypercube (d : ℕ) (r : ℝ) : IsCompact (hypercube d r) := by
  have hclosed : IsClosed (hypercube d r) := by
    have heq : hypercube d r =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ |x i|) ⁻¹' Iic r := by
      ext x; simp [hypercube]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Iic.preimage (continuous_abs.comp (continuous_coord i))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt d * max r 0, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hle : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, max r 0 ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |x i| ≤ max r 0 := (hx i).trans (le_max_left r 0)
    have habs : |max r 0| = max r 0 := abs_of_nonneg (le_max_right r 0)
    simpa [Real.norm_eq_abs, sq_abs, habs] using sq_le_sq.mpr (habs.symm ▸ hi)
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, max r 0 ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt ((d : ℝ) * max r 0 ^ 2) := by simp
    _ = Real.sqrt d * max r 0 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (le_max_right r 0)]

/-- For $r > 0$, the coordinate hypercube $[-r, r]^d$ is a compact $d$-dimensional topological
disk. -/
theorem isTopologicalDisk_hypercube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    IsTopologicalDisk d (hypercube d r) := by
  have hint : (interior (hypercube d r)).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨ball 0 r, ?_, isOpen_ball, mem_ball_self hr⟩⟩
    intro x hx i
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq] at hx
    have hsingle : (x i) ^ 2 ≤ ∑ j : Fin d, ‖x j‖ ^ 2 := by
      have hterm : (x i) ^ 2 = ‖x i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
    exact le_of_lt ((Real.abs_le_sqrt hsingle).trans_lt hx)
  exact TauCeti.nonempty_homeomorph_closedBall_of_convex (convex_hypercube d r)
    (isCompact_hypercube d r) hint rfl

/-- Compact product hypercylinder $R = I^u \times I^s \subseteq \mathbb{R}^{n_u} \times
\mathbb{R}^{n_s}$. -/
def hypercylinder {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s))) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  I_u ×ˢ I_s

theorem hypercylinder_def {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s))) :
    hypercylinder I_u I_s = I_u ×ˢ I_s := by rfl

@[simp, grind =]
theorem mem_hypercylinder_iff {n_u n_s : ℕ} {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    {p : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    p ∈ hypercylinder I_u I_s ↔ p.1 ∈ I_u ∧ p.2 ∈ I_s := by rfl

/-! ### Horizontal Disks, Slices, and Horizontal / Vertical Slabs -/

/-- Horizontal disk $d(s_0) = I^u \times \{s_0\}$ at vertical level $s_0$. -/
def horizontalDisk {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (s₀ : EuclideanSpace ℝ (Fin n_s)) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  I_u ×ˢ {s₀}

theorem horizontalDisk_def {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (s₀ : EuclideanSpace ℝ (Fin n_s)) :
    horizontalDisk I_u s₀ = I_u ×ˢ {s₀} := by rfl

@[simp, grind =]
theorem mem_horizontalDisk_iff {n_u n_s : ℕ} {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {s₀ : EuclideanSpace ℝ (Fin n_s)}
    {p : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    p ∈ horizontalDisk I_u s₀ ↔ p.1 ∈ I_u ∧ p.2 = s₀ := by
  simp [horizontalDisk]

/-- Graph $\{(u, \psi(u)) \mid u \in I^u\}$ of $\psi : \mathbb{R}^{n_u} \to \mathbb{R}^{n_s}$
over $I^u$. -/
def horizontalSliceGraph {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (ψ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_s)) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  {p | p.1 ∈ I_u ∧ p.2 = ψ p.1}

theorem horizontalSliceGraph_def {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (ψ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_s)) :
    horizontalSliceGraph I_u ψ = {p | p.1 ∈ I_u ∧ p.2 = ψ p.1} := by rfl

@[simp, grind =]
theorem mem_horizontalSliceGraph_iff {n_u n_s : ℕ} {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {ψ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_s)}
    {p : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    p ∈ horizontalSliceGraph I_u ψ ↔ p.1 ∈ I_u ∧ p.2 = ψ p.1 := by rfl

/-- A subset $h \subseteq R = I^u \times I^s$ is a horizontal slice of $R$ if there exists a
continuous map $\psi : I^u \to I^s$ whose graph is $h$. -/
def IsHorizontalSlice {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s)))
    (h : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))) : Prop :=
  ∃ ψ : I_u → I_s, Continuous ψ ∧
    h = {p ∈ hypercylinder I_u I_s |
      ∃ hu : p.1 ∈ I_u, p.2 = (ψ ⟨p.1, hu⟩ : EuclideanSpace ℝ (Fin n_s))}

@[simp, grind =]
theorem isHorizontalSlice_iff {n_u n_s : ℕ} {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    {h : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))} :
    IsHorizontalSlice I_u I_s h ↔
      ∃ ψ : I_u → I_s, Continuous ψ ∧
        h = {p ∈ hypercylinder I_u I_s |
          ∃ hu : p.1 ∈ I_u, p.2 = (ψ ⟨p.1, hu⟩ : EuclideanSpace ℝ (Fin n_s))} := by
  rfl

/-- Constructor for `IsHorizontalSlice` from an ambient map $\psi : \mathbb{R}^{n_u} \to
\mathbb{R}^{n_s}$ continuous on $I^u$ and mapping $I^u$ into $I^s$. -/
theorem isHorizontalSlice_horizontalSliceGraph {n_u n_s : ℕ}
    {I_u : Set (EuclideanSpace ℝ (Fin n_u))} {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    {ψ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_s)}
    (hcont : ContinuousOn ψ I_u) (hmaps : MapsTo ψ I_u I_s) :
    IsHorizontalSlice I_u I_s (horizontalSliceGraph I_u ψ) := by
  refine ⟨hmaps.restrict ψ I_u I_s, hcont.mapsToRestrict hmaps, ?_⟩
  ext ⟨u, s⟩
  simp only [mem_horizontalSliceGraph_iff, mem_ofPred_eq, mem_hypercylinder_iff]
  refine ⟨fun ⟨hu, hs⟩ ↦ ⟨⟨hu, hs ▸ hmaps hu⟩, hu, hs⟩, fun ⟨_, hu, hs⟩ ↦ ⟨hu, hs⟩⟩

/-- Continuity of a set-valued map $\Phi : X \to \mathcal{P}(Y)$ with respect to the Hausdorff
distance `Metric.hausdorffDist` with finite extended Hausdorff distance `hausdorffEDist ≠ ⊤`. -/
def IsHausdorffContinuous {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (Φ : X → Set Y) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : X, dist x' x < δ →
    hausdorffEDist (Φ x') (Φ x) ≠ ⊤ ∧ hausdorffDist (Φ x') (Φ x) < ε

@[simp, grind =]
theorem isHausdorffContinuous_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {Φ : X → Set Y} :
    IsHausdorffContinuous Φ ↔
      ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : X, dist x' x < δ →
        hausdorffEDist (Φ x') (Φ x) ≠ ⊤ ∧ hausdorffDist (Φ x') (Φ x) < ε := by rfl

/-- A subset $H \subseteq R = I^u \times I^s$ is a horizontal slab of $R$ if there exists a
Hausdorff-continuous set-valued map $\Psi : I^u \to \mathcal{C}(I^s)$ into nonempty closed
subsets of $I^s$ whose fiberwise graph is $H$. -/
def IsHorizontalSlab {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s)))
    (H : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))) : Prop :=
  ∃ Ψ : I_u → Set (EuclideanSpace ℝ (Fin n_s)),
    (∀ u : I_u, (Ψ u).Nonempty ∧ IsClosed ((Subtype.val : I_s → _) ⁻¹' Ψ u) ∧ Ψ u ⊆ I_s) ∧
    IsHausdorffContinuous Ψ ∧
    H = {p ∈ hypercylinder I_u I_s | ∃ hu : p.1 ∈ I_u, p.2 ∈ Ψ ⟨p.1, hu⟩}

@[simp, grind =]
theorem isHorizontalSlab_iff {n_u n_s : ℕ} {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    {H : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))} :
    IsHorizontalSlab I_u I_s H ↔
      ∃ Ψ : I_u → Set (EuclideanSpace ℝ (Fin n_s)),
        (∀ u : I_u, (Ψ u).Nonempty ∧ IsClosed ((Subtype.val : I_s → _) ⁻¹' Ψ u) ∧ Ψ u ⊆ I_s) ∧
        IsHausdorffContinuous Ψ ∧
        H = {p ∈ hypercylinder I_u I_s | ∃ hu : p.1 ∈ I_u, p.2 ∈ Ψ ⟨p.1, hu⟩} := by rfl

/-- A subset $V \subseteq R = I^u \times I^s$ is a vertical slab of $R$ if there exists a
Hausdorff-continuous set-valued map $\Phi : I^s \to \mathcal{C}(I^u)$ into nonempty closed
subsets of $I^u$ whose fiberwise graph is $V$. -/
def IsVerticalSlab {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s)))
    (V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))) : Prop :=
  ∃ Φ : I_s → Set (EuclideanSpace ℝ (Fin n_u)),
    (∀ s : I_s, (Φ s).Nonempty ∧ IsClosed ((Subtype.val : I_u → _) ⁻¹' Φ s) ∧ Φ s ⊆ I_u) ∧
    IsHausdorffContinuous Φ ∧
    V = {p ∈ hypercylinder I_u I_s | ∃ hs : p.2 ∈ I_s, p.1 ∈ Φ ⟨p.2, hs⟩}

@[simp, grind =]
theorem isVerticalSlab_iff {n_u n_s : ℕ} {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    {V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))} :
    IsVerticalSlab I_u I_s V ↔
      ∃ Φ : I_s → Set (EuclideanSpace ℝ (Fin n_u)),
        (∀ s : I_s, (Φ s).Nonempty ∧ IsClosed ((Subtype.val : I_u → _) ⁻¹' Φ s) ∧ Φ s ⊆ I_u) ∧
        IsHausdorffContinuous Φ ∧
        V = {p ∈ hypercylinder I_u I_s | ∃ hs : p.2 ∈ I_s, p.1 ∈ Φ ⟨p.2, hs⟩} := by rfl

/-- Topological horseshoe slice-crossing condition: for every $s \in I^s$, the image
$f(d(s)) \cap R$ decomposes into $N$ pairwise disjoint horizontal slices of $R$. -/
def HasDisjointHorizontalSlices {n_u n_s : ℕ} (N : ℕ)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s))) : Prop :=
  ∀ s ∈ I_s, ∃ h : Fin N → Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)),
    (∀ i : Fin N, IsHorizontalSlice I_u I_s (h i)) ∧
    Pairwise (Disjoint on h) ∧
    f '' horizontalDisk I_u s ∩ hypercylinder I_u I_s = ⋃ i : Fin N, h i

@[simp, grind =]
theorem hasDisjointHorizontalSlices_iff {n_u n_s : ℕ} {N : ℕ}
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))} :
    HasDisjointHorizontalSlices N f I_u I_s ↔
      ∀ s ∈ I_s, ∃ h : Fin N → Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)),
        (∀ i : Fin N, IsHorizontalSlice I_u I_s (h i)) ∧
        Pairwise (Disjoint on h) ∧
        f '' horizontalDisk I_u s ∩ hypercylinder I_u I_s = ⋃ i : Fin N, h i := by rfl

/-! ### Devaney–Nitecki Threshold and Hypercube Radius -/

/-- Classical Devaney–Nitecki parameter threshold $5 + 2\sqrt{5}$ for the quadratic Hénon
horseshoe. -/
noncomputable def devaneyThreshold : ℝ := 5 + 2 * Real.sqrt 5

theorem devaneyThreshold_def : devaneyThreshold = 5 + 2 * Real.sqrt 5 := by rfl

/-- Fundamental hypercube half-width $r(a) = 1 + \sqrt{1 + a}$. -/
noncomputable def devaneyRadius (a : ℝ) : ℝ := 1 + Real.sqrt (1 + a)

theorem devaneyRadius_def (a : ℝ) : devaneyRadius a = 1 + Real.sqrt (1 + a) := by rfl

/-- Positivity of $r(a) = 1 + \sqrt{1 + a}$ for all $a \in \mathbb{R}$. -/
theorem devaneyRadius_pos (a : ℝ) : 0 < devaneyRadius a := by
  have h0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  linarith [devaneyRadius_def a]

/-- Lower bound $5 + 2\sqrt{5} > 9$. -/
theorem nine_lt_devaneyThreshold : (9 : ℝ) < devaneyThreshold := by
  rw [devaneyThreshold_def]
  have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- Quadratic identity $r(a)^2 = a + 2 r(a)$ for $a \ge -1$. -/
theorem devaneyRadius_sq {a : ℝ} (ha : -1 ≤ a) :
    devaneyRadius a ^ 2 = a + 2 * devaneyRadius a := by
  rw [devaneyRadius_def]
  have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  linarith

/-- Key gap positivity $a - 2 r(a) > 0$ whenever $a > 5 + 2\sqrt{5}$. -/
theorem sub_two_mul_devaneyRadius_pos {a : ℝ} (ha : devaneyThreshold < a) :
    0 < a - 2 * devaneyRadius a := by
  have ha9 : 9 < a := nine_lt_devaneyThreshold.trans ha
  have h1a : 0 ≤ 1 + a := by linarith
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsub : 1 + Real.sqrt 5 < Real.sqrt (1 + a) := by
    have hsq1 : (1 + Real.sqrt 5) ^ 2 = 6 + 2 * Real.sqrt 5 := by
      have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : (1 + Real.sqrt 5) ^ 2 < 1 + a := by
      rw [devaneyThreshold_def] at ha
      linarith
    exact (Real.lt_sqrt (by positivity)).mpr hlt
  have hkey : 2 * (1 + Real.sqrt (1 + a)) < Real.sqrt (1 + a) ^ 2 - 1 := by
    have hdiff : 0 < (Real.sqrt (1 + a) - (1 + Real.sqrt 5)) *
        (Real.sqrt (1 + a) - (1 - Real.sqrt 5)) :=
      mul_pos (by linarith) (by linarith)
    have hs5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [devaneyRadius_def]
  have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt h1a
  linarith

/-- Master branch bound: for $a > 5 + 2\sqrt{5}$ and $|u|, |t| \le r(a)$, the radicand
$a - u - t$ satisfies $0 < a - u - t \le r(a)^2$. -/
theorem devaney_radicand_bounds {a u t : ℝ} (ha : devaneyThreshold < a)
    (hu : |u| ≤ devaneyRadius a) (ht : |t| ≤ devaneyRadius a) :
    0 < a - u - t ∧ a - u - t ≤ devaneyRadius a ^ 2 := by
  have ha9 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  refine ⟨?_, ?_⟩
  · linarith [sub_two_mul_devaneyRadius_pos ha]
  · linarith [devaneyRadius_sq ha9]

end Papers.arxiv_2509_08251
