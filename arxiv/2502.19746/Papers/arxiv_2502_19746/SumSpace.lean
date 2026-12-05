module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An Isometric Embedding of
   the $\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the
   Gromov-Hausdorff Space", arXiv:2502.19746, https://arxiv.org/abs/2502.19746. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_19746.Preliminaries

/-!
# The Sum Space $\mathfrak{S}_{r,n}(X)$, Diameter Sphere Membership, and Upper Bound

This module constructs the glued compact metric space $\mathfrak{S}_{r,n}(X)$ from Section 3 of
Takuma Byakuno, *An Isometric Embedding of the $\ell^\infty$ product space of two bounded subspaces
of the Gromov-Hausdorff Space into the Gromov-Hausdorff Space*
(`GHBs2GHBs.tex`, `arXiv:2502.19746`):

- Given $r > 0$, $n \in \mathbb{N}$, and $X = (X_k)_{k=1}^n \in (\mathcal{M}_{\le r})^n$, the
  disjoint union `GromovHausdorff.GHSumCarrier hr X` adjoins the two-point base layer
  $X_0 = \{p^1, p^{-1}\}$ (`Bool`, with $d_0(p^1, p^{-1}) = 3r$) to the canonical compact metric
  representatives `(X k : GHSpace).Rep`, separated by inter-layer distance $5r |l - k|$.
- Proof that `GromovHausdorff.GHSumCarrier hr X` is a nonempty compact metric space, with exact
  diameter $5rn$ when $n \ge 1$ (`GromovHausdorff.diam_univ_ghSumCarrier`), so the induced map
  `GromovHausdorff.ghSumSphere hr : (Fin n → ghBall r) → ghSphere (5 * r * n)` lands in
  $\mathcal{B}(5rn)$.
- The Gromov–Hausdorff distance upper bound
  `GromovHausdorff.ghDist_ghSumCarrier_le` and `GromovHausdorff.dist_ghSum_le`, showing
  $d_{\mathrm{GH}}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y)) \le
  \max_{k=1,\ldots,n} d_{\mathrm{GH}}(X_k, Y_k)$.
- Right-hand isometry congruence (`GromovHausdorff.ghDist_congr_right`) and representative
  invariance (`GromovHausdorff.ghDist_toGHSpace_rep`) from Section 2.

## Main declarations

- `GromovHausdorff.ghDist_congr_right`, `GromovHausdorff.ghDist_toGHSpace_rep`:
  isometry congruence and class-representative invariance of `ghDist`.
- `GromovHausdorff.GHSumCarrier`, `GromovHausdorff.GHSumCarrier.layer`,
  `GromovHausdorff.GHSumCarrier.instMetricSpace`, `GromovHausdorff.GHSumCarrier.instCompactSpace`,
  `GromovHausdorff.GHSumCarrier.instNonempty`: the glued disjoint-union metric space
  $\mathfrak{S}_{r,n}(X)$.
- `GromovHausdorff.ghSum`, `GromovHausdorff.ghSum_def`, `GromovHausdorff.ghDiam_ghSum`,
  `GromovHausdorff.ghSum_mem_ghSphere`, `GromovHausdorff.ghSumSphere`:
  the map $\mathfrak{S}_{r,n} : (\mathcal{M}_{\le r})^n \to \mathcal{B}(5rn)$ and its diameter
  $5rn$.
- `GromovHausdorff.ghDist_ghSumCarrier_le`, `GromovHausdorff.dist_ghSum_le`:
  the upper bound
  $d_{\mathrm{GH}}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y)) \le d_\infty(X, Y)$.

## Source correspondence

In `GHBs2GHBs.tex`:
- Section 2 (`lines 204–206`): `GromovHausdorff.ghDist_congr_right`,
  `GromovHausdorff.ghDist_toGHSpace_rep`.
- Section 3 (`lines 212–235`): `GromovHausdorff.GHSumCarrier`,
  `GromovHausdorff.GHSumCarrier.layer`, `GromovHausdorff.GHSumCarrier.instMetricSpace`,
  `GromovHausdorff.GHSumCarrier.instCompactSpace`, `GromovHausdorff.GHSumCarrier.instNonempty`,
  `GromovHausdorff.diam_univ_ghSumCarrier`, `GromovHausdorff.ghSum`,
  `GromovHausdorff.ghDiam_ghSum`, `GromovHausdorff.ghSum_mem_ghSphere`,
  `GromovHausdorff.ghSumSphere`.
- Section 3 (`lines 237–262`): `GromovHausdorff.ghDist_ghSumCarrier_le`,
  `GromovHausdorff.dist_ghSum_le`.

-/

public section

open Metric Set GromovHausdorff

namespace Papers.arxiv_2502_19746

/-! ### Additional Section 2 Congruence Lemmas -/

section Section2Congruence

/-- Gromov–Hausdorff distance is invariant under replacing the second space by an isometric
copy. -/
theorem ghDist_congr_right {X Y Z : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    (e : Y ≃ᵢ Z) : ghDist X Y = ghDist X Z := by
  rw [ghDist, ghDist, toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨e⟩]

/-- Gromov–Hausdorff distance between nonempty compact metric spaces equals the distance between
the canonical representatives of their classes in `GHSpace`. -/
theorem ghDist_toGHSpace_rep {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist (toGHSpace X).Rep (toGHSpace Y).Rep = ghDist X Y := by
  rw [← dist_ghDist, ← ghDist]

end Section2Congruence

/-! ### The Disjoint-Union Carrier $\mathfrak{S}_{r,n}(X)$ and Metric Structure -/

section SumCarrier

/-- The disjoint union space $\mathfrak{S}_{r,n}(X) = X_0 \sqcup \bigsqcup_{k=1}^n X_k$
associated to an $n$-tuple $X$ in $\mathcal{M}_{\le r}$ ($r > 0$). Here `base true` represents
$p^1$, `base false` represents $p^{-1}$, and `block k x` represents $x \in X_{k+1}$. -/
inductive GHSumCarrier {r : ℝ} (hr : 0 < r) {n : ℕ} (X : Fin n → ghBall r) : Type
  | base (b : Bool) : GHSumCarrier hr X
  | block (k : Fin n) (x : (X k : GHSpace).Rep) : GHSumCarrier hr X

namespace GHSumCarrier

section Basic

variable {r : ℝ} {hr : 0 < r} {n : ℕ} {X : Fin n → ghBall r}

/-- The layer index of a point in `GHSumCarrier`: $0$ on the base pair $X_0$, and `k.1 + 1` on
the block $X_{k+1}$. -/
def layer : GHSumCarrier hr X → ℕ
  | .base _ => 0
  | .block k _ => k.1 + 1

/-- Definitional formula for `GHSumCarrier.layer` on `base`. -/
@[simp, grind =]
lemma layer_base (b : Bool) : layer (base b : GHSumCarrier hr X) = 0 := by
  rfl

/-- Definitional formula for `GHSumCarrier.layer` on `block`. -/
@[simp, grind =]
lemma layer_block (k : Fin n) (x : (X k : GHSpace).Rep) :
    layer (block k x : GHSumCarrier hr X) = k.1 + 1 := by
  rfl

/-- Every point in `GHSumCarrier` has layer index at most $n$. -/
lemma layer_le (p : GHSumCarrier hr X) : p.layer ≤ n := by
  cases p with
  | base _ => exact Nat.zero_le n
  | block k _ => exact k.isLt

/-- A point has layer index $0$ if and only if it belongs to the base pair $X_0$. -/
@[simp, grind =]
lemma layer_eq_zero_iff (p : GHSumCarrier hr X) : p.layer = 0 ↔ ∃ b : Bool, p = .base b := by
  cases p with
  | base b => simp
  | block k x => simp

/-- Every `GHSumCarrier hr X` is nonempty, inhabited by `base true` ($p^1$). -/
instance instNonempty : Nonempty (GHSumCarrier hr X) :=
  ⟨.base true⟩

/-- Block-to-block distance inside `GHSumCarrier`, equal to `dist` within a single block and
$5r |k_1 - k_2|$ between distinct blocks. -/
@[expose]
noncomputable def blockDist (k₁ : Fin n) (x₁ : (X k₁ : GHSpace).Rep) (k₂ : Fin n)
    (x₂ : (X k₂ : GHSpace).Rep) : ℝ :=
  if h : k₁ = k₂ then dist x₁ (h ▸ x₂) else 5 * r * |((k₁ : ℕ) : ℝ) - ((k₂ : ℕ) : ℝ)|

private lemma blockDist_same (k : Fin n) (x₁ x₂ : (X k : GHSpace).Rep) :
    blockDist (X := X) k x₁ k x₂ = dist x₁ x₂ := by
  simp [blockDist]

private lemma blockDist_ne {k₁ k₂ : Fin n} (h : k₁ ≠ k₂) (x₁ : (X k₁ : GHSpace).Rep)
    (x₂ : (X k₂ : GHSpace).Rep) :
    blockDist (X := X) k₁ x₁ k₂ x₂ = 5 * r * |((k₁ : ℕ) : ℝ) - ((k₂ : ℕ) : ℝ)| := by
  simp [blockDist, h]

private lemma blockDist_comm (k₁ : Fin n) (x₁ : (X k₁ : GHSpace).Rep) (k₂ : Fin n)
    (x₂ : (X k₂ : GHSpace).Rep) :
    blockDist (X := X) k₁ x₁ k₂ x₂ = blockDist (X := X) k₂ x₂ k₁ x₁ := by
  by_cases h : k₁ = k₂
  · subst h
    simp [blockDist_same, dist_comm]
  · rw [blockDist_ne h, blockDist_ne (Ne.symm h), abs_sub_comm]

private lemma blockDist_nonneg (hr : 0 < r) (k₁ : Fin n) (x₁ : (X k₁ : GHSpace).Rep)
    (k₂ : Fin n) (x₂ : (X k₂ : GHSpace).Rep) :
    0 ≤ blockDist (X := X) k₁ x₁ k₂ x₂ := by
  by_cases h : k₁ = k₂
  · subst h
    rw [blockDist_same]
    exact dist_nonneg
  · rw [blockDist_ne h]
    have hr0 : 0 ≤ r := hr.le
    positivity

/-- The explicit distance function $d_X^{r,n}$ on `GHSumCarrier hr X`: $d_0(p^1, p^{-1}) = 3r$ on
$X_0$, $d_k$ within each block $X_k$, and $5r |l - k|$ between distinct layers $k \ne l$. -/
@[expose]
noncomputable def ghSumDist (p q : GHSumCarrier hr X) : ℝ :=
  match p, q with
  | .base b₁, .base b₂ => if b₁ = b₂ then 0 else 3 * r
  | .block k₁ x₁, .block k₂ x₂ => blockDist (X := X) k₁ x₁ k₂ x₂
  | .base _, .block k _ => 5 * r * ((k : ℕ) + 1)
  | .block k _, .base _ => 5 * r * ((k : ℕ) + 1)

private lemma ghSumDist_nonneg (p q : GHSumCarrier hr X) : 0 ≤ ghSumDist p q := by
  cases p with
  | base b₁ =>
    cases q with
    | base b₂ =>
      dsimp only [ghSumDist]
      split_ifs
      · exact le_rfl
      · linarith
    | block k₂ x₂ =>
      dsimp only [ghSumDist]
      have hr0 : 0 ≤ r := hr.le
      positivity
  | block k₁ x₁ =>
    cases q with
    | base b₂ =>
      dsimp only [ghSumDist]
      have hr0 : 0 ≤ r := hr.le
      positivity
    | block k₂ x₂ =>
      exact blockDist_nonneg hr _ _ _ _

private lemma ghSumDist_of_layer_ne {p q : GHSumCarrier hr X} (hpq : p.layer ≠ q.layer) :
    ghSumDist p q = 5 * r * |((p.layer : ℕ) : ℝ) - ((q.layer : ℕ) : ℝ)| := by
  cases p with
  | base b₁ =>
    cases q with
    | base b₂ => simp at hpq
    | block k₂ x₂ =>
      simp only [ghSumDist, layer_base, layer_block, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
  | block k₁ x₁ =>
    cases q with
    | base b₂ =>
      simp only [ghSumDist, layer_block, layer_base, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
        sub_zero]
      rw [abs_of_nonneg (by positivity)]
    | block k₂ x₂ =>
      have hk : k₁ ≠ k₂ := fun h ↦ hpq (by simp [h])
      simp only [ghSumDist, blockDist_ne hk, layer_block, Nat.cast_add, Nat.cast_one]
      ring_nf

private lemma five_mul_le_ghSumDist_of_layer_ne {p q : GHSumCarrier hr X}
    (hpq : p.layer ≠ q.layer) : 5 * r ≤ ghSumDist p q := by
  rw [ghSumDist_of_layer_ne hpq]
  have hdiff : (1 : ℝ) ≤ |((p.layer : ℕ) : ℝ) - ((q.layer : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hpq with h | h
    · have h1 : (p.layer : ℝ) + 1 ≤ q.layer := by exact_mod_cast h
      rw [abs_of_neg (by linarith), neg_sub]
      linarith
    · have h1 : (q.layer : ℝ) + 1 ≤ p.layer := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  nlinarith

private lemma ghSumDist_le_three_mul_of_layer_eq {p q : GHSumCarrier hr X}
    (hpq : p.layer = q.layer) : ghSumDist p q ≤ 3 * r := by
  cases p with
  | base b₁ =>
    cases q with
    | base b₂ =>
      dsimp only [ghSumDist]
      split_ifs <;> linarith
    | block k₂ x₂ => simp at hpq
  | block k₁ x₁ =>
    cases q with
    | base b₂ => simp at hpq
    | block k₂ x₂ =>
      have hk : k₁ = k₂ := Fin.ext (by simpa [layer] using hpq)
      subst hk
      change blockDist (X := X) k₁ x₁ k₁ x₂ ≤ 3 * r
      rw [blockDist_same]
      have hdiam : dist x₁ x₂ ≤ ghDiam (X k₁ : GHSpace) := by
        rw [ghDiam_def]
        exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₁) (mem_univ x₂)
      have hk_ball : ghDiam (X k₁ : GHSpace) ≤ r := mem_ghBall_iff.1 (X k₁).2
      linarith

/-- Self-distance vanishes for `ghSumDist`. -/
lemma ghSumDist_self (p : GHSumCarrier hr X) : ghSumDist p p = 0 := by
  cases p with
  | base b => simp [ghSumDist]
  | block k x =>
    change blockDist (X := X) k x k x = 0
    simp [blockDist_same]

/-- Symmetry of `ghSumDist`. -/
lemma ghSumDist_comm (p q : GHSumCarrier hr X) : ghSumDist p q = ghSumDist q p := by
  cases p with
  | base b₁ =>
    cases q with
    | base b₂ => simp [ghSumDist, eq_comm]
    | block k₂ x₂ => rfl
  | block k₁ x₁ =>
    cases q with
    | base b₂ => rfl
    | block k₂ x₂ => exact blockDist_comm _ _ _ _

/-- Triangle inequality for `ghSumDist`. -/
lemma ghSumDist_triangle (p q s : GHSumCarrier hr X) :
    ghSumDist p s ≤ ghSumDist p q + ghSumDist q s := by
  by_cases hps : p.layer = s.layer
  · by_cases hpq : p.layer = q.layer
    · cases p with
      | base b₁ =>
        cases q with
        | base b₂ =>
          cases s with
          | base b₃ =>
            cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [ghSumDist] <;> linarith
          | block _ _ => simp at hps
        | block _ _ => simp at hpq
      | block k₁ x₁ =>
        cases q with
        | base _ => simp at hpq
        | block k₂ x₂ =>
          cases s with
          | base _ => simp at hps
          | block k₃ x₃ =>
            have hk12 : k₁ = k₂ := Fin.ext (by simpa [layer] using hpq)
            have hk13 : k₁ = k₃ := Fin.ext (by simpa [layer] using hps)
            subst hk12; subst hk13
            change blockDist (X := X) k₁ x₁ k₁ x₃ ≤
              blockDist (X := X) k₁ x₁ k₁ x₂ + blockDist (X := X) k₁ x₂ k₁ x₃
            simp only [blockDist_same]
            exact dist_triangle x₁ x₂ x₃
    · have hqs : q.layer ≠ s.layer := fun h ↦ hpq (hps.trans h.symm)
      have h1 := ghSumDist_le_three_mul_of_layer_eq hps
      have h2 := five_mul_le_ghSumDist_of_layer_ne hpq
      have h3 := five_mul_le_ghSumDist_of_layer_ne hqs
      linarith
  · by_cases hpq : p.layer = q.layer
    · have hqs : q.layer ≠ s.layer := fun h ↦ hps (hpq.trans h)
      rw [ghSumDist_of_layer_ne hps, ghSumDist_of_layer_ne hqs, hpq]
      linarith [ghSumDist_nonneg p q]
    · by_cases hqs : q.layer = s.layer
      · rw [ghSumDist_of_layer_ne hps, ghSumDist_of_layer_ne hpq, hqs]
        linarith [ghSumDist_nonneg q s]
      · rw [ghSumDist_of_layer_ne hps, ghSumDist_of_layer_ne hpq, ghSumDist_of_layer_ne hqs]
        have htri : |((p.layer : ℕ) : ℝ) - ((s.layer : ℕ) : ℝ)| ≤
            |((p.layer : ℕ) : ℝ) - ((q.layer : ℕ) : ℝ)| +
              |((q.layer : ℕ) : ℝ) - ((s.layer : ℕ) : ℝ)| :=
          abs_sub_le ((p.layer : ℕ) : ℝ) ((q.layer : ℕ) : ℝ) ((s.layer : ℕ) : ℝ)
        nlinarith

/-- Zero `ghSumDist` implies equality in `GHSumCarrier`. -/
lemma eq_of_ghSumDist_eq_zero {p q : GHSumCarrier hr X} (hpq : ghSumDist p q = 0) :
    p = q := by
  by_cases hlayer : p.layer = q.layer
  · cases p with
    | base b₁ =>
      cases q with
      | base b₂ =>
        dsimp only [ghSumDist] at hpq
        split_ifs at hpq with hb
        · simp [hb]
        · linarith
      | block _ _ => simp at hlayer
    | block k₁ x₁ =>
      cases q with
      | base _ => simp at hlayer
      | block k₂ x₂ =>
        have hk : k₁ = k₂ := Fin.ext (by simpa [layer] using hlayer)
        subst hk
        change blockDist (X := X) k₁ x₁ k₁ x₂ = 0 at hpq
        rw [blockDist_same] at hpq
        rw [eq_of_dist_eq_zero hpq]
  · have h5 := five_mul_le_ghSumDist_of_layer_ne hlayer
    linarith

/-- The metric space structure on `GHSumCarrier hr X` determined by `ghSumDist`. -/
noncomputable instance instMetricSpace : MetricSpace (GHSumCarrier hr X) where
  dist := ghSumDist
  dist_self := ghSumDist_self
  dist_comm := ghSumDist_comm
  dist_triangle := ghSumDist_triangle
  eq_of_dist_eq_zero := eq_of_ghSumDist_eq_zero

/-- Distance between two points in the base layer $X_0 = \{p^1, p^{-1}\}$. -/
@[simp, grind =]
lemma dist_base_base (b₁ b₂ : Bool) :
    dist (base b₁ : GHSumCarrier hr X) (base b₂) = if b₁ = b₂ then 0 else 3 * r := by
  rfl

/-- Distance between a base point in $X_0$ and a point in block $X_{k+1}$. -/
@[simp, grind =]
lemma dist_base_block (b : Bool) (k : Fin n) (x : (X k : GHSpace).Rep) :
    dist (base b : GHSumCarrier hr X) (block k x) = 5 * r * ((k : ℕ) + 1) := by
  rfl

/-- Distance between a point in block $X_{k+1}$ and a base point in $X_0$. -/
@[simp, grind =]
lemma dist_block_base (k : Fin n) (x : (X k : GHSpace).Rep) (b : Bool) :
    dist (block k x : GHSumCarrier hr X) (base b) = 5 * r * ((k : ℕ) + 1) := by
  rfl

/-- Distance between two points in the same block $X_{k+1}$. -/
@[simp, grind =]
lemma dist_block_same (k : Fin n) (x₁ x₂ : (X k : GHSpace).Rep) :
    dist (block k x₁ : GHSumCarrier hr X) (block k x₂) = dist x₁ x₂ :=
  blockDist_same k x₁ x₂

/-- Distance between points in distinct blocks $X_{k_1+1}$ and $X_{k_2+1}$ ($k_1 \ne k_2$). -/
lemma dist_block_ne {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) (x₁ : (X k₁ : GHSpace).Rep)
    (x₂ : (X k₂ : GHSpace).Rep) :
    dist (block k₁ x₁ : GHSumCarrier hr X) (block k₂ x₂) =
      5 * r * |((k₁ : ℕ) : ℝ) - ((k₂ : ℕ) : ℝ)| :=
  blockDist_ne hk x₁ x₂

/-- Distance between any two points in distinct layers of `GHSumCarrier hr X`. -/
lemma dist_of_layer_ne {p q : GHSumCarrier hr X} (hpq : p.layer ≠ q.layer) :
    dist p q = 5 * r * |((p.layer : ℕ) : ℝ) - ((q.layer : ℕ) : ℝ)| :=
  ghSumDist_of_layer_ne hpq

/-- Points in distinct layers of `GHSumCarrier hr X` are at distance at least $5r$. -/
lemma five_mul_le_dist_of_layer_ne {p q : GHSumCarrier hr X} (hpq : p.layer ≠ q.layer) :
    5 * r ≤ dist p q :=
  five_mul_le_ghSumDist_of_layer_ne hpq

/-- Points in the same layer of `GHSumCarrier hr X` are at distance at most $3r$. -/
lemma dist_le_three_mul_of_layer_eq {p q : GHSumCarrier hr X} (hpq : p.layer = q.layer) :
    dist p q ≤ 3 * r :=
  ghSumDist_le_three_mul_of_layer_eq hpq

/-- Each block inclusion `block k : (X k : GHSpace).Rep → GHSumCarrier hr X` is an isometry. -/
lemma isometry_block (k : Fin n) : Isometry (block k : (X k : GHSpace).Rep → GHSumCarrier hr X) :=
  Isometry.of_dist_eq fun x₁ x₂ ↦ dist_block_same k x₁ x₂

/-- Every `GHSumCarrier hr X` is a compact metric space (finite union of compact layers). -/
instance instCompactSpace : CompactSpace (GHSumCarrier hr X) := by
  refine ⟨?_⟩
  have huniv : (univ : Set (GHSumCarrier hr X)) =
      {.base true, .base false} ∪ ⋃ k : Fin n, range (block k) := by
    ext p
    simp only [mem_univ, mem_union, mem_insert_iff, mem_singleton_iff, mem_iUnion, mem_range,
      true_iff]
    cases p with
    | base b =>
      left
      cases b <;> simp
    | block k x =>
      right
      exact ⟨k, x, rfl⟩
  rw [huniv]
  refine (((Set.finite_singleton _).insert _).isCompact).union (isCompact_iUnion fun k ↦ ?_)
  exact isCompact_range (isometry_block k).continuous

end Basic

end GHSumCarrier

end SumCarrier

/-! ### The Map $\mathfrak{S}_{r,n}$, Sphere Membership $\mathcal{B}(5rn)$, and Upper Bound -/

section SumMap

/-- The glued metric space $\mathfrak{S}_{r,n}(X)$ viewed as an element of `GHSpace`. -/
noncomputable def ghSum {r : ℝ} (hr : 0 < r) {n : ℕ} (X : Fin n → ghBall r) : GHSpace :=
  toGHSpace (GHSumCarrier hr X)

/-- Definitional formula for `GromovHausdorff.ghSum`. -/
lemma ghSum_def {r : ℝ} (hr : 0 < r) {n : ℕ} (X : Fin n → ghBall r) :
    ghSum hr X = toGHSpace (GHSumCarrier hr X) := by
  rfl

/-- For $n \ge 1$ and $r > 0$, the glued space `GHSumCarrier hr X` has exact diameter $5rn$. -/
theorem diam_univ_ghSumCarrier {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n]
    (X : Fin n → ghBall r) :
    diam (univ : Set (GHSumCarrier hr X)) = 5 * r * n := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by positivity) fun p _ q _ ↦ ?_
    by_cases hpq : p.layer = q.layer
    · calc
        dist p q ≤ 3 * r := GHSumCarrier.dist_le_three_mul_of_layer_eq hpq
        _ ≤ 5 * r * 1 := by linarith
        _ ≤ 5 * r * n := by gcongr
    · rw [GHSumCarrier.dist_of_layer_ne hpq]
      have hdiff : |((p.layer : ℕ) : ℝ) - ((q.layer : ℕ) : ℝ)| ≤ n := by
        have hp_le : (p.layer : ℝ) ≤ n := by exact_mod_cast p.layer_le
        have hq_le : (q.layer : ℝ) ≤ n := by exact_mod_cast q.layer_le
        have hp0 : (0 : ℝ) ≤ p.layer := Nat.cast_nonneg _
        have hq0 : (0 : ℝ) ≤ q.layer := Nat.cast_nonneg _
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  · let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
    let xLast : (X kLast : GHSpace).Rep := Classical.arbitrary _
    have hle := dist_le_diam_of_mem (isCompact_univ (X := GHSumCarrier hr X)).isBounded
      (mem_univ (.base true)) (mem_univ (.block kLast xLast))
    have hd : dist (GHSumCarrier.base true : GHSumCarrier hr X) (.block kLast xLast) =
        5 * r * n := by
      rw [GHSumCarrier.dist_base_block]
      have hcast : ((kLast : ℕ) : ℝ) + 1 = (n : ℝ) := by
        have hnat : (kLast : ℕ) + 1 = n := Nat.sub_add_cancel hn_pos
        exact_mod_cast hnat
      rw [hcast]
    linarith

/-- For $n \ge 1$ and $r > 0$, `GromovHausdorff.ghSum hr X` has diameter $5rn$. -/
@[simp, grind =]
theorem ghDiam_ghSum {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] (X : Fin n → ghBall r) :
    ghDiam (ghSum hr X) = 5 * r * n := by
  rw [ghSum_def, ghDiam_toGHSpace, diam_univ_ghSumCarrier hr X]

/-- For $n \ge 1$ and $r > 0$, `GromovHausdorff.ghSum hr X` belongs to the diameter sphere
$\mathcal{B}(5rn)$. -/
theorem ghSum_mem_ghSphere {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] (X : Fin n → ghBall r) :
    ghSum hr X ∈ ghSphere (5 * r * n) :=
  mem_ghSphere_iff.2 (ghDiam_ghSum hr X)

/-- The map $\mathfrak{S}_{r,n} : (\mathcal{M}_{\le r})^n \to \mathcal{B}(5rn)$ landing
explicitly in the diameter sphere $\mathcal{B}(5rn)$. -/
noncomputable def ghSumSphere {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] (X : Fin n → ghBall r) :
    ghSphere (5 * r * n) :=
  ⟨ghSum hr X, ghSum_mem_ghSphere hr X⟩

/-- Coercion of `GromovHausdorff.ghSumSphere` to `GHSpace` equals `GromovHausdorff.ghSum`. -/
@[simp, grind =]
lemma coe_ghSumSphere {r : ℝ} (hr : 0 < r) {n : ℕ} [NeZero n] (X : Fin n → ghBall r) :
    (ghSumSphere hr X : GHSpace) = ghSum hr X := by
  rfl

/-- Upper bound for `GromovHausdorff.ghSumCarrier`:
$d_{\mathrm{GH}}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y)) \le
\sup_{k} d_{\mathrm{GH}}(X_k, Y_k)$. -/
theorem ghDist_ghSumCarrier_le {r : ℝ} (hr : 0 < r) {n : ℕ} (X Y : Fin n → ghBall r) :
    ghDist (GHSumCarrier hr X) (GHSumCarrier hr Y) ≤ dist X Y := by
  by_cases hn : n = 0
  · subst hn
    have hXY : X = Y := Subsingleton.elim X Y
    subst hXY
    rw [ghDist, dist_self, dist_self]
  · refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
    have hX_lt : ∀ k : Fin n,
        ghDist (X k : GHSpace).Rep (Y k : GHSpace).Rep < ε := fun k ↦ by
      rw [← dist_ghDist]
      exact (dist_le_pi_dist X Y k).trans_lt hε
    choose R_k hR_k using fun k : Fin n ↦
      exists_isMetricCorrespondence_correspondenceDistortion_lt (hX_lt k)
    let R : Set (GHSumCarrier hr X × GHSumCarrier hr Y) :=
      {p | (∃ b : Bool, p = (.base b, .base b)) ∨
        ∃ (k : Fin n) (x : (X k : GHSpace).Rep) (y : (Y k : GHSpace).Rep),
          p = (.block k x, .block k y) ∧ (x, y) ∈ R_k k}
    have hR : IsMetricCorrespondence R := by
      refine isMetricCorrespondence_iff.2 ⟨fun p ↦ ?_, fun q ↦ ?_⟩
      · cases p with
        | base b => exact ⟨.base b, Or.inl ⟨b, rfl⟩⟩
        | block k x =>
          obtain ⟨y, hy⟩ := (isMetricCorrespondence_iff.1 (hR_k k).1).1 x
          exact ⟨.block k y, Or.inr ⟨k, x, y, rfl, hy⟩⟩
      · cases q with
        | base b => exact ⟨.base b, Or.inl ⟨b, rfl⟩⟩
        | block k y =>
          obtain ⟨x, hx⟩ := (isMetricCorrespondence_iff.1 (hR_k k).1).2 y
          exact ⟨.block k x, Or.inr ⟨k, x, y, rfl, hx⟩⟩
    have hε_pos : 0 < ε := lt_of_le_of_lt dist_nonneg hε
    have hdis : correspondenceDistortion R ≤ 2 * ε := by
      refine correspondenceDistortion_le_of_compact (by linarith) fun p hp q hq ↦ ?_
      rcases hp with ⟨b₁, rfl⟩ | ⟨k₁, x₁, y₁, rfl, hp1⟩ <;>
        rcases hq with ⟨b₂, rfl⟩ | ⟨k₂, x₂, y₂, rfl, hq1⟩
      · simp only [GHSumCarrier.dist_base_base, sub_self, abs_zero]
        linarith
      · simp only [GHSumCarrier.dist_base_block, sub_self, abs_zero]
        linarith
      · simp only [GHSumCarrier.dist_block_base, sub_self, abs_zero]
        linarith
      · by_cases hk : k₁ = k₂
        · subst hk
          simp only [GHSumCarrier.dist_block_same]
          exact (abs_dist_sub_le_correspondenceDistortion_of_compact hp1 hq1).trans
            (hR_k k₁).2.le
        · simp only [GHSumCarrier.dist_block_ne hk, sub_self, abs_zero]
          linarith
    exact (ghDist_le_half_correspondenceDistortion hR).trans (by linarith)

/-- Upper bound on the distance between glued spaces in `GHSpace`:
$\mathrm{dist}(\mathfrak{S}_{r,n}(X), \mathfrak{S}_{r,n}(Y)) \le \mathrm{dist}(X, Y)$. -/
theorem dist_ghSum_le {r : ℝ} (hr : 0 < r) {n : ℕ} (X Y : Fin n → ghBall r) :
    dist (ghSum hr X) (ghSum hr Y) ≤ dist X Y :=
  ghDist_ghSumCarrier_le hr X Y

end SumMap

end Papers.arxiv_2502_19746

end
