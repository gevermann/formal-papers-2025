module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12327.Defs
public import Papers.arxiv_2511_12327.SetProperties

import PaperLib.Topology.Order.SorgenfreyPlane

/-!
# Normality of the Sorgenfrey Square Without Uncountable Decreasing Maps

This module formalizes Przymusiński's anti-diagonal covering lemma
and proves that for any subset $E \subseteq \mathbb{R}$ admitting no uncountable strictly
decreasing partial self-maps (and in particular for any subset admitting no uncountable
non-identity strictly monotone self-maps, or any $2$-entangled or entangled subset of
$\mathbb{R}$), the Sorgenfrey square $(E[\leq])^2$ (`SorgenfreySquare E`) is normal, proved under
standard Lean axioms:

- **Euclidean closure decomposition and complement covering**: Given subsets $A, B$ of
  `SorgenfreySquare E`, splitting $A = (A \cap \overline{B}^E) \cup (A \setminus \overline{B}^E)$
  via `euclideanClosureInSquare E B`, the exterior piece $A \setminus \overline{B}^E$ always has
  `HasCoveringProperty` with respect to $B$ because the Euclidean square $E \times E$ is regular
  and hereditarily Lindelöf and `toEuclideanSquare E` is continuous.
- **Rational anti-diagonal decomposition and Przymusiński's Lemma**:
  For disjoint closed sets $A, B \subseteq (X[\leq])^2$, an open cover $\mathcal{A}$ of $A$, and
  basic Sorgenfrey radii $r_z = \frac{1}{\mathrm{nIdx}(z) + 1}$ disjoint from $B$, the interior
  piece $A_1 = A \cap \overline{B}^E$ decomposes as the countable union over $q \in \mathbb{Q}$ of
  `antidiagSlice X A₁ nIdx q`. On each slice, $x_1 < x_2$ implies $y_2 \le y_1$, so removing the
  multi-valued fiber union $L_q$ (covered by countably many sets of $\mathcal{A}$ via
  Lindelöfness) leaves the graph $G_q$ of a strictly decreasing map (`lem_przymusinski_part1`).
  When every disjoint closed pair $(A, B)$ admits such a closure-disjoint open cover $\mathcal{A}$
  in which each $G_q$ is also countably covered by $\mathcal{A}$, $(X[\leq])^2$ is normal
  (`normalSpace_of_przymusinski_covering`), while omitting universal quantification over $(A, B)$ or
  closure-disjointness of $\mathcal{A}$ fails on $X = \mathbb{R}$
  (`not_lem_przymusinski_literal_part2`, `not_lem_przymusinski_without_closure_disjoint`).
- **Normality of $(E[\leq])^2$**: When every strictly decreasing partial
  map $g : D \to \mathbb{R}$ with $D \subseteq E$ and $g(D) \subseteq E$ has countable domain,
  each $G_q$ is countable and hence Lindelöf, so `(E[\leq])^2` is normal
  (`normalSpace_sorgenfreySquare_of_forall_strictAnti_countable`). Specializing to
  `HasNoUncountableNonIdMonotone E`, `IsNEntangled 2 E`, and `IsEntangled E` yields normality (and
  pseudonormality) of $(E[\leq])^2$ in each setting.

## Main declarations

- `Papers.arxiv_2511_12327.euclideanClosureInSquare`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_compl_euclideanClosureInSquare`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_sdiff_euclideanClosureInSquare`
- `Papers.arxiv_2511_12327.antidiagSlice`,
  `Papers.arxiv_2511_12327.iUnion_antidiagSlice_eq`,
  `Papers.arxiv_2511_12327.antidiagSlice_snd_le_of_fst_lt`,
  `Papers.arxiv_2511_12327.antidiagSlice_fst_le_of_snd_lt`
- `Papers.arxiv_2511_12327.countable_multiFst_of_nonincreasing`,
  `Papers.arxiv_2511_12327.countable_multiSnd_of_nonincreasing`,
  `Papers.arxiv_2511_12327.multiFstFiber`, `Papers.arxiv_2511_12327.multiSndFiber`,
  `Papers.arxiv_2511_12327.isLindelof_multiFstFiber_of_nonincreasing`,
  `Papers.arxiv_2511_12327.isLindelof_multiSndFiber_of_nonincreasing`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_multiFiber_union_of_nonincreasing`,
  `Papers.arxiv_2511_12327.exists_strictAnti_graph_sdiff_multiFiber_of_nonincreasing`,
  `Papers.arxiv_2511_12327.countable_sdiff_multiFiber_of_nonincreasing`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_sdiff_multiFiber_of_nonincreasing`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_of_nonincreasing`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_antidiagSlice`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_inter_euclideanClosureInSquare`,
  `Papers.arxiv_2511_12327.hasCoveringProperty_of_forall_strictAnti_countable`
- `Papers.arxiv_2511_12327.lem_przymusinski_part1`,
  `Papers.arxiv_2511_12327.normalSpace_of_przymusinski_covering`,
  `Papers.arxiv_2511_12327.not_lem_przymusinski_literal_part2`,
  `Papers.arxiv_2511_12327.not_lem_przymusinski_without_closure_disjoint`
- `Papers.arxiv_2511_12327.normalSpace_sorgenfreySquare_of_forall_strictAnti_countable`,
  `Papers.arxiv_2511_12327.HasNoUncountableNonIdMonotone`,
  `Papers.arxiv_2511_12327.normalSpace_sorgenfreySquare_of_no_uncountable_nonid_monotone`,
  `normalSpace_sorgenfreySquare_of_forall_strictAnti_or_strictMono_countable`,
  `Papers.arxiv_2511_12327.hasNoUncountableNonIdMonotone_of_isTwoEntangled`,
  `Papers.arxiv_2511_12327.normalSpace_sorgenfreySquare_of_isTwoEntangled`,
  `Papers.arxiv_2511_12327.normalSpace_sorgenfreySquare_of_isEntangled`

## Source correspondence

- Section 1 (`main.tex`, lines 251, 255) and Section 2
  (lines 384, 462): entangled and $2$-entangled sets admit no uncountable non-identity monotone
  self-maps (`hasNoUncountableNonIdMonotone_of_isTwoEntangled`) and have normal (and pseudonormal)
  Sorgenfrey squares (`normalSpace_sorgenfreySquare_of_isTwoEntangled`,
  `normalSpace_sorgenfreySquare_of_isEntangled`,
  `isPseudonormalSpace_sorgenfreySquare_of_isTwoEntangled`).
- Section 2, `\label{lem:przymusinski}` (`main.tex`,
  lines 466–474): `lem_przymusinski_part1`, `normalSpace_of_przymusinski_covering`,
  `not_lem_przymusinski_literal_part2`, and `not_lem_przymusinski_without_closure_disjoint`,
  supported by `euclideanClosureInSquare`, `antidiagSlice`, `multiFstFiber`, and `multiSndFiber`.
- Section 2, `\label{thm:E^2normal}` (`main.tex`,
  lines 476–481): `normalSpace_sorgenfreySquare_of_forall_strictAnti_countable`,
  `normalSpace_sorgenfreySquare_of_no_uncountable_nonid_monotone`,
  `normalSpace_sorgenfreySquare_of_forall_strictAnti_or_strictMono_countable`.

## Formalization notes

In `\label{lem:przymusinski}` (`main.tex`, lines 466–474), Part (2)
is stated after fixing a single closed pair $A, B \subseteq X^2$ and an open cover $\mathcal{A}$ of
$A$ without explicitly quantifying universally over all disjoint closed pairs $(A, B)$ or requiring
$\overline{U} \cap B = \emptyset$ for $U \in \mathcal{A}$; `not_lem_przymusinski_literal_part2` and
`not_lem_przymusinski_without_closure_disjoint` show that both side conditions are necessary on
$\mathbb{R}$, while `normalSpace_of_przymusinski_covering` formalizes the intended universally
quantified closure-disjoint criterion.
-/

public section

namespace Papers.arxiv_2511_12327

open Filter _root_.Set Topology

/-! ### Euclidean Closure Pullback and Exterior Covering -/

/-- Pullback to `SorgenfreySquare E` of the Euclidean closure of the image of $B$ in $E \times E$:
the set $\overline{B}^E$ of points in $(E[\leq])^2$ whose coordinate pair in $E \times E$ lies in
the Euclidean closure of `toEuclideanSquare E '' B`. -/
def euclideanClosureInSquare (E : Set ℝ) (B : Set (SorgenfreySquare E)) :
    Set (SorgenfreySquare E) :=
  toEuclideanSquare E ⁻¹' closure (toEuclideanSquare E '' B)

lemma euclideanClosureInSquare_def (E : Set ℝ) (B : Set (SorgenfreySquare E)) :
    euclideanClosureInSquare E B =
      toEuclideanSquare E ⁻¹' closure (toEuclideanSquare E '' B) := by
  exact Eq.refl _

@[simp, grind =] lemma mem_euclideanClosureInSquare_iff {E : Set ℝ}
    {B : Set (SorgenfreySquare E)} {z : SorgenfreySquare E} :
    z ∈ euclideanClosureInSquare E B ↔
      toEuclideanSquare E z ∈ closure (toEuclideanSquare E '' B) := Iff.rfl

/-- Every set $B \subseteq (E[\leq])^2$ is contained in `euclideanClosureInSquare E B`. -/
theorem subset_euclideanClosureInSquare {E : Set ℝ} (B : Set (SorgenfreySquare E)) :
    B ⊆ euclideanClosureInSquare E B :=
  fun z hz ↦ subset_closure ⟨z, hz, rfl⟩

/-- Monotonicity of `euclideanClosureInSquare E` with respect to set inclusion. -/
theorem euclideanClosureInSquare_mono {E : Set ℝ} {B₁ B₂ : Set (SorgenfreySquare E)}
    (h : B₁ ⊆ B₂) : euclideanClosureInSquare E B₁ ⊆ euclideanClosureInSquare E B₂ :=
  Set.preimage_mono (closure_mono (Set.image_mono h))

/-- `euclideanClosureInSquare E B` is Sorgenfrey-closed because `toEuclideanSquare E` is
continuous. -/
theorem isClosed_euclideanClosureInSquare (E : Set ℝ) (B : Set (SorgenfreySquare E)) :
    IsClosed (euclideanClosureInSquare E B) :=
  isClosed_closure.preimage continuous_toEuclideanSquare

/-- The Sorgenfrey closure of $B$ is contained in `euclideanClosureInSquare E B`. -/
theorem closure_subset_euclideanClosureInSquare {E : Set ℝ} (B : Set (SorgenfreySquare E)) :
    closure B ⊆ euclideanClosureInSquare E B :=
  closure_minimal (subset_euclideanClosureInSquare B) (isClosed_euclideanClosureInSquare E B)

/-- Decomposition $A = (A \cap \overline{B}^E) \cup (A \setminus \overline{B}^E)$ of any subset
$A \subseteq (E[\leq])^2$ into its intersection and set difference with
`euclideanClosureInSquare E B`. -/
theorem inter_euclideanClosureInSquare_union_sdiff {E : Set ℝ}
    (A B : Set (SorgenfreySquare E)) :
    (A ∩ euclideanClosureInSquare E B) ∪ (A \ euclideanClosureInSquare E B) = A :=
  Set.inter_union_sdiff A (euclideanClosureInSquare E B)

/-- Characterization of `euclideanClosureInSquare E B` via the ambient Euclidean closure of
`valRealPair '' B` in $\mathbb{R} \times \mathbb{R}$. -/
theorem mem_euclideanClosureInSquare_iff_valRealPair {E : Set ℝ}
    {B : Set (SorgenfreySquare E)} {z : SorgenfreySquare E} :
    z ∈ euclideanClosureInSquare E B ↔ z.valRealPair ∈ closure (valRealPair '' B) := by
  let emb : E × E → ℝ × ℝ := Prod.map Subtype.val Subtype.val
  have hemb : Topology.IsInducing emb :=
    Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
  have hcomp : emb ∘ toEuclideanSquare E = valRealPair := by
    funext w
    ext <;> simp [emb]
  have hz_eq : emb (toEuclideanSquare E z) = z.valRealPair := congrFun hcomp z
  rw [mem_euclideanClosureInSquare_iff, hemb.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Set.image_comp, hcomp, hz_eq]

/-- If $z$ belongs to `euclideanClosureInSquare E B` and $W \subseteq \mathbb{R} \times \mathbb{R}$
is a Euclidean open neighborhood of `z.valRealPair`, then $W$ contains `b.valRealPair` for some
$b \in B$. -/
theorem exists_mem_of_mem_euclideanClosureInSquare {E : Set ℝ} {B : Set (SorgenfreySquare E)}
    {z : SorgenfreySquare E} (hz : z ∈ euclideanClosureInSquare E B) {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hzW : z.valRealPair ∈ W) :
    ∃ b ∈ B, b.valRealPair ∈ W := by
  rw [mem_euclideanClosureInSquare_iff_valRealPair, mem_closure_iff] at hz
  rcases hz W hW hzW with ⟨_, hwW, b, hbB, rfl⟩
  exact ⟨b, hbB, hwW⟩

/-- The complement `(euclideanClosureInSquare E B)ᶜ` of the Euclidean closure of $B$ in
`SorgenfreySquare E` has the covering property with respect to $B$: the Euclidean square
$E \times E$ is regular and hereditarily Lindelöf, and continuous preimages under
`toEuclideanSquare E` preserve open covers with closures disjoint from $B$. -/
theorem hasCoveringProperty_compl_euclideanClosureInSquare {E : Set ℝ}
    (B : Set (SorgenfreySquare E)) :
    HasCoveringProperty (euclideanClosureInSquare E B)ᶜ B := by
  let F : Set (E × E) := closure (toEuclideanSquare E '' B)
  have hcovE : HasCoveringProperty Fᶜ F :=
    IsLindelof.hasCoveringProperty (HereditarilyLindelofSpace.isLindelof Fᶜ) isClosed_closure
      disjoint_compl_left
  rw [hasCoveringProperty_iff] at hcovE ⊢
  rcases hcovE with ⟨W, hWcov, hW⟩
  refine ⟨fun n ↦ toEuclideanSquare E ⁻¹' W n, fun z hz ↦ ?_, fun n ↦ ?_⟩
  · have hzF : toEuclideanSquare E z ∈ Fᶜ := hz
    rcases Set.mem_iUnion.mp (hWcov hzF) with ⟨n, hzn⟩
    exact Set.mem_iUnion.mpr ⟨n, hzn⟩
  · refine ⟨(hW n).1.preimage continuous_toEuclideanSquare, ?_⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzcl, hzB⟩ ↦ ?_
    have hzWcl : toEuclideanSquare E z ∈ closure (W n) :=
      closure_minimal (Set.preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_toEuclideanSquare) hzcl
    have hzF : toEuclideanSquare E z ∈ F := subset_closure ⟨z, hzB, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp (hW n).2 (toEuclideanSquare E z) ⟨hzWcl, hzF⟩

/-- For any subsets $A, B \subseteq (E[\leq])^2$, the exterior difference
$A \setminus \overline{B}^E$ (`A \ euclideanClosureInSquare E B`) has the covering property with
respect to $B$. -/
theorem hasCoveringProperty_sdiff_euclideanClosureInSquare {E : Set ℝ}
    {A B : Set (SorgenfreySquare E)} :
    HasCoveringProperty (A \ euclideanClosureInSquare E B) B :=
  (hasCoveringProperty_compl_euclideanClosureInSquare B).mono
    (fun _ hz ↦ hz.2) Subset.rfl

/-! ### Rational Anti-Diagonal Slices and Non-Increasing Geometry -/

/-- For a closed subset $B \subseteq (E[\leq])^2$ and a subset $A$ disjoint from $B$, there exists
a radius-index assignment $\mathrm{nIdx} : (E[\leq])^2 \to \mathbb{N}$ such that for every
$z \in A$, the basic Sorgenfrey square of radius $\frac{1}{\mathrm{nIdx}(z) + 1}$ at $z$ is
disjoint from $B$. -/
theorem exists_radius_nat_disjoint_of_isClosed {E : Set ℝ}
    {A B : Set (SorgenfreySquare E)} (hB : IsClosed B) (hdisj : Disjoint A B) :
    ∃ nIdx : SorgenfreySquare E → ℕ, ∀ z ∈ A,
      Disjoint (sorgenfreySquareBasicNhds E z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B := by
  classical
  have hopen : ∀ w ∈ Bᶜ, ∃ n : ℕ,
      sorgenfreySquareBasicNhds E w.valRealPair (1 / ((n : ℝ) + 1)) ⊆ Bᶜ :=
    isOpen_sorgenfreySquare_iff_nat.mp hB.isOpen_compl
  refine ⟨fun z ↦ if hz : z ∈ Bᶜ then (hopen z hz).choose else 0, fun z hzA ↦ ?_⟩
  have hzBc : z ∈ Bᶜ := Disjoint.subset_compl_right hdisj hzA
  have hsub : sorgenfreySquareBasicNhds E z.valRealPair
      (1 / (((if hz : z ∈ Bᶜ then (hopen z hz).choose else 0 : ℕ) : ℝ) + 1)) ⊆ Bᶜ := by
    split_ifs
    exact (hopen z hzBc).choose_spec
  exact Set.disjoint_left.mpr fun w hwU hwB ↦ hsub hwU hwB

/-- Given $A_1 \subseteq (E[\leq])^2$, a radius-index function
$\mathrm{nIdx} : (E[\leq])^2 \to \mathbb{N}$, and $q \in \mathbb{Q}$, `antidiagSlice E A₁ nIdx q`
is the anti-diagonal slice
$\{z = (x, y) \in A_1 \mid x + y < q < x + y + \frac{1}{\mathrm{nIdx}(z) + 1}\}$ of points in
$A_1$ whose open basic square $(x, x + r_z) \times (y, y + r_z)$ intersects the line $x + y = q$. -/
def antidiagSlice (E : Set ℝ) (A₁ : Set (SorgenfreySquare E))
    (nIdx : SorgenfreySquare E → ℕ) (q : ℚ) : Set (SorgenfreySquare E) :=
  {z ∈ A₁ | z.1.valReal + z.2.valReal < (q : ℝ) ∧
    (q : ℝ) < z.1.valReal + z.2.valReal + 1 / ((nIdx z : ℝ) + 1)}

lemma antidiagSlice_def (E : Set ℝ) (A₁ : Set (SorgenfreySquare E))
    (nIdx : SorgenfreySquare E → ℕ) (q : ℚ) :
    antidiagSlice E A₁ nIdx q =
      {z ∈ A₁ | z.1.valReal + z.2.valReal < (q : ℝ) ∧
        (q : ℝ) < z.1.valReal + z.2.valReal + 1 / ((nIdx z : ℝ) + 1)} := by
  exact Eq.refl _

@[simp, grind =] lemma mem_antidiagSlice_iff {E : Set ℝ} {A₁ : Set (SorgenfreySquare E)}
    {nIdx : SorgenfreySquare E → ℕ} {q : ℚ} {z : SorgenfreySquare E} :
    z ∈ antidiagSlice E A₁ nIdx q ↔
      z ∈ A₁ ∧ z.1.valReal + z.2.valReal < (q : ℝ) ∧
        (q : ℝ) < z.1.valReal + z.2.valReal + 1 / ((nIdx z : ℝ) + 1) := Iff.rfl

/-- Every rational anti-diagonal slice `antidiagSlice E A₁ nIdx q` is contained in $A_1$. -/
theorem antidiagSlice_subset {E : Set ℝ} {A₁ : Set (SorgenfreySquare E)}
    {nIdx : SorgenfreySquare E → ℕ} {q : ℚ} :
    antidiagSlice E A₁ nIdx q ⊆ A₁ :=
  fun _ hz ↦ hz.1

/-- Union decomposition $A_1 = \bigcup_{q \in \mathbb{Q}} A_q$: because every nonempty open
interval $(x + y, x + y + \frac{1}{\mathrm{nIdx}(z) + 1}) \subseteq \mathbb{R}$ contains a rational
number, the slices `antidiagSlice E A₁ nIdx q` cover $A_1$. -/
theorem iUnion_antidiagSlice_eq (E : Set ℝ) (A₁ : Set (SorgenfreySquare E))
    (nIdx : SorgenfreySquare E → ℕ) :
    ⋃ q : ℚ, antidiagSlice E A₁ nIdx q = A₁ := by
  ext z
  simp only [Set.mem_iUnion, mem_antidiagSlice_iff]
  refine ⟨fun ⟨_, hz, _, _⟩ ↦ hz, fun hz ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 / ((nIdx z : ℝ) + 1) := by positivity
  rcases exists_rat_btwn (lt_add_of_pos_right (z.1.valReal + z.2.valReal) hpos) with
    ⟨q, hq₁, hq₂⟩
  exact ⟨q, hz, hq₁, hq₂⟩

/-- **Non-increasing property of anti-diagonal slices**: if $A_1 \subseteq \overline{B}^E$ and
every $z \in A_1$ has basic Sorgenfrey neighborhood of radius $\frac{1}{\mathrm{nIdx}(z) + 1}$
disjoint from $B$, then for any $z_1, z_2 \in \mathrm{antidiagSlice}\, E\, A_1\, \mathrm{nIdx}\, q$
with $x_1 < x_2$, we have $y_2 \le y_1$. -/
theorem antidiagSlice_snd_le_of_fst_lt {E : Set ℝ} {A₁ B : Set (SorgenfreySquare E)}
    {nIdx : SorgenfreySquare E → ℕ} {q : ℚ}
    (hA₁ : A₁ ⊆ euclideanClosureInSquare E B)
    (hnIdx : ∀ z ∈ A₁,
      Disjoint (sorgenfreySquareBasicNhds E z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B)
    {z₁ z₂ : SorgenfreySquare E}
    (hz₁ : z₁ ∈ antidiagSlice E A₁ nIdx q) (hz₂ : z₂ ∈ antidiagSlice E A₁ nIdx q)
    (hx : z₁.1.valReal < z₂.1.valReal) :
    z₂.2.valReal ≤ z₁.2.valReal := by
  by_contra! hy
  rcases mem_antidiagSlice_iff.mp hz₁ with ⟨hz₁A, _, hq_lt₁⟩
  rcases mem_antidiagSlice_iff.mp hz₂ with ⟨hz₂A, hq_gt₂, _⟩
  let r₁ : ℝ := 1 / ((nIdx z₁ : ℝ) + 1)
  have hx_ub : z₂.1.valReal < z₁.1.valReal + r₁ := by dsimp [r₁]; linarith
  have hy_ub : z₂.2.valReal < z₁.2.valReal + r₁ := by dsimp [r₁]; linarith
  let W : Set (ℝ × ℝ) :=
    Set.Ioo z₁.1.valReal (z₁.1.valReal + r₁) ×ˢ Set.Ioo z₁.2.valReal (z₁.2.valReal + r₁)
  have hz₂W : z₂.valRealPair ∈ W := ⟨⟨hx, hx_ub⟩, ⟨hy, hy_ub⟩⟩
  rcases exists_mem_of_mem_euclideanClosureInSquare (hA₁ hz₂A) (isOpen_Ioo.prod isOpen_Ioo) hz₂W
    with ⟨b, hbB, hbW⟩
  have hbU : b ∈ sorgenfreySquareBasicNhds E z₁.valRealPair r₁ := by
    rw [mem_sorgenfreySquareBasicNhds_iff]
    exact ⟨⟨hbW.1.1.le, hbW.1.2⟩, ⟨hbW.2.1.le, hbW.2.2⟩⟩
  exact Set.disjoint_left.mp (hnIdx z₁ hz₁A) hbU hbB

/-- Contrapositive form of `antidiagSlice_snd_le_of_fst_lt`: on any rational anti-diagonal slice,
$y_1 < y_2$ implies $x_2 \le x_1$. -/
theorem antidiagSlice_fst_le_of_snd_lt {E : Set ℝ} {A₁ B : Set (SorgenfreySquare E)}
    {nIdx : SorgenfreySquare E → ℕ} {q : ℚ}
    (hA₁ : A₁ ⊆ euclideanClosureInSquare E B)
    (hnIdx : ∀ z ∈ A₁,
      Disjoint (sorgenfreySquareBasicNhds E z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B)
    {z₁ z₂ : SorgenfreySquare E}
    (hz₁ : z₁ ∈ antidiagSlice E A₁ nIdx q) (hz₂ : z₂ ∈ antidiagSlice E A₁ nIdx q)
    (hy : z₁.2.valReal < z₂.2.valReal) :
    z₂.1.valReal ≤ z₁.1.valReal := by
  by_contra! hx
  exact not_le_of_gt hy (antidiagSlice_snd_le_of_fst_lt hA₁ hnIdx hz₁ hz₂ hx)

/-! ### Countability of Multi-Valued Projections and Covering of Non-Increasing Sets -/

/-- For any subset $S \subseteq (E[\leq])^2$ satisfying the non-increasing property
($x_1 < x_2 \implies y_2 \le y_1$), the set $M_1$ of first real coordinates admitting two points in
$S$ with strictly ordered second coordinates is countable, because the open intervals
$(\alpha_x, \beta_x)$ for distinct $x \in M_1$ are pairwise disjoint in $\mathbb{R}$. -/
theorem countable_multiFst_of_nonincreasing {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal) :
    {x : ℝ | ∃ z₁ ∈ S, ∃ z₂ ∈ S,
      z₁.1.valReal = x ∧ z₂.1.valReal = x ∧ z₁.2.valReal < z₂.2.valReal}.Countable := by
  let M₁ : Set ℝ := {x : ℝ | ∃ z₁ ∈ S, ∃ z₂ ∈ S,
    z₁.1.valReal = x ∧ z₂.1.valReal = x ∧ z₁.2.valReal < z₂.2.valReal}
  have hex : ∀ x : M₁, ∃ z₁ z₂ : SorgenfreySquare E,
      z₁ ∈ S ∧ z₂ ∈ S ∧ z₁.1.valReal = x.1 ∧ z₂.1.valReal = x.1 ∧
        z₁.2.valReal < z₂.2.valReal := fun x ↦ by
    rcases x.2 with ⟨z₁, hz₁S, z₂, hz₂S, hx₁, hx₂, hlt⟩
    exact ⟨z₁, z₂, hz₁S, hz₂S, hx₁, hx₂, hlt⟩
  choose z₁ z₂ hz₁S hz₂S hx₁ hx₂ hlt using hex
  have hrat : ∀ x : M₁, ∃ q : ℚ, (z₁ x).2.valReal < (q : ℝ) ∧ (q : ℝ) < (z₂ x).2.valReal :=
    fun x ↦ exists_rat_btwn (hlt x)
  choose qRat hq₁ hq₂ using hrat
  have hinj : Function.Injective qRat := by
    intro u v hqeq
    by_contra hne
    have hune : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hune with huv | hvu
    · have hle : (z₂ v).2.valReal ≤ (z₁ u).2.valReal :=
        hS (z₁ u) (hz₁S u) (z₂ v) (hz₂S v) (by rw [hx₁ u, hx₂ v]; exact huv)
      have hqv : (qRat u : ℝ) < (z₂ v).2.valReal := hqeq ▸ hq₂ v
      linarith [hq₁ u]
    · have hle : (z₂ u).2.valReal ≤ (z₁ v).2.valReal :=
        hS (z₁ v) (hz₁S v) (z₂ u) (hz₂S u) (by rw [hx₁ v, hx₂ u]; exact hvu)
      have hqu : (qRat v : ℝ) < (z₂ u).2.valReal := hqeq.symm ▸ hq₂ u
      linarith [hq₁ v]
  have : Countable M₁ := hinj.countable
  exact Set.to_countable M₁

/-- Symmetric second-coordinate countability: for any subset $S \subseteq (E[\leq])^2$ satisfying
$x_1 < x_2 \implies y_2 \le y_1$, the set $M_2$ of second real coordinates admitting two points in
$S$ with strictly ordered first coordinates is countable. -/
theorem countable_multiSnd_of_nonincreasing {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal) :
    {y : ℝ | ∃ z₁ ∈ S, ∃ z₂ ∈ S,
      z₁.2.valReal = y ∧ z₂.2.valReal = y ∧ z₁.1.valReal < z₂.1.valReal}.Countable := by
  let S' : Set (SorgenfreySquare E) := Prod.swap ⁻¹' S
  have hS' : ∀ w₁ ∈ S', ∀ w₂ ∈ S',
      w₁.1.valReal < w₂.1.valReal → w₂.2.valReal ≤ w₁.2.valReal := by
    intro w₁ hw₁ w₂ hw₂ hlt
    by_contra! hgt
    exact not_le_of_gt hlt (hS (Prod.swap w₁) hw₁ (Prod.swap w₂) hw₂ hgt)
  have heq : {y : ℝ | ∃ z₁ ∈ S, ∃ z₂ ∈ S,
      z₁.2.valReal = y ∧ z₂.2.valReal = y ∧ z₁.1.valReal < z₂.1.valReal} =
    {y : ℝ | ∃ w₁ ∈ S', ∃ w₂ ∈ S',
      w₁.1.valReal = y ∧ w₂.1.valReal = y ∧ w₁.2.valReal < w₂.2.valReal} := by
    ext y
    constructor
    · rintro ⟨z₁, hz₁, z₂, hz₂, hy₁, hy₂, hlt⟩
      exact ⟨Prod.swap z₁, hz₁, Prod.swap z₂, hz₂, hy₁, hy₂, hlt⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, hy₁, hy₂, hlt⟩
      exact ⟨Prod.swap w₁, hw₁, Prod.swap w₂, hw₂, hy₁, hy₂, hlt⟩
  rw [heq]
  exact countable_multiFst_of_nonincreasing hS'

/-- The vertical multi-valued fiber subset $L_1 = \{z \in S \mid \exists w \in S,\, w \neq z \land
w_1 = z_1\}$ of points in $S$ sharing their first coordinate with another point of $S$. -/
def multiFstFiber (E : Set ℝ) (S : Set (SorgenfreySquare E)) : Set (SorgenfreySquare E) :=
  {z ∈ S | ∃ w ∈ S, w ≠ z ∧ w.1.valReal = z.1.valReal}

lemma multiFstFiber_def (E : Set ℝ) (S : Set (SorgenfreySquare E)) :
    multiFstFiber E S = {z ∈ S | ∃ w ∈ S, w ≠ z ∧ w.1.valReal = z.1.valReal} := by
  exact Eq.refl _

@[simp, grind =] lemma mem_multiFstFiber_iff {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    {z : SorgenfreySquare E} :
    z ∈ multiFstFiber E S ↔ z ∈ S ∧ ∃ w ∈ S, w ≠ z ∧ w.1.valReal = z.1.valReal := Iff.rfl

/-- The horizontal multi-valued fiber subset $L_2 = \{z \in S \mid \exists w \in S,\, w \neq z \land
w_2 = z_2\}$ of points in $S$ sharing their second coordinate with another point of $S$. -/
def multiSndFiber (E : Set ℝ) (S : Set (SorgenfreySquare E)) : Set (SorgenfreySquare E) :=
  {z ∈ S | ∃ w ∈ S, w ≠ z ∧ w.2.valReal = z.2.valReal}

lemma multiSndFiber_def (E : Set ℝ) (S : Set (SorgenfreySquare E)) :
    multiSndFiber E S = {z ∈ S | ∃ w ∈ S, w ≠ z ∧ w.2.valReal = z.2.valReal} := by
  exact Eq.refl _

@[simp, grind =] lemma mem_multiSndFiber_iff {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    {z : SorgenfreySquare E} :
    z ∈ multiSndFiber E S ↔ z ∈ S ∧ ∃ w ∈ S, w ≠ z ∧ w.2.valReal = z.2.valReal := Iff.rfl

private lemma fst_mem_multiFst_of_mem_multiFstFiber {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    {z : SorgenfreySquare E} (hz : z ∈ multiFstFiber E S) :
    z.1.valReal ∈ {x : ℝ | ∃ z₁ ∈ S, ∃ z₂ ∈ S,
      z₁.1.valReal = x ∧ z₂.1.valReal = x ∧ z₁.2.valReal < z₂.2.valReal} := by
  rcases mem_multiFstFiber_iff.mp hz with ⟨hzS, w, hwS, hwz, hx⟩
  have hne₂ : w.2.valReal ≠ z.2.valReal := fun hy ↦
    hwz (Prod.ext (SorgenfreySubspace.valReal_injective hx)
      (SorgenfreySubspace.valReal_injective hy))
  rcases lt_or_gt_of_ne hne₂ with hlt | hgt
  · exact ⟨w, hwS, z, hzS, hx, rfl, hlt⟩
  · exact ⟨z, hzS, w, hwS, rfl, hx, hgt⟩

private lemma snd_mem_multiSnd_of_mem_multiSndFiber {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    {z : SorgenfreySquare E} (hz : z ∈ multiSndFiber E S) :
    z.2.valReal ∈ {y : ℝ | ∃ z₁ ∈ S, ∃ z₂ ∈ S,
      z₁.2.valReal = y ∧ z₂.2.valReal = y ∧ z₁.1.valReal < z₂.1.valReal} := by
  rcases mem_multiSndFiber_iff.mp hz with ⟨hzS, w, hwS, hwz, hy⟩
  have hne₁ : w.1.valReal ≠ z.1.valReal := fun hx ↦
    hwz (Prod.ext (SorgenfreySubspace.valReal_injective hx)
      (SorgenfreySubspace.valReal_injective hy))
  rcases lt_or_gt_of_ne hne₁ with hlt | hgt
  · exact ⟨w, hwS, z, hzS, hy, rfl, hlt⟩
  · exact ⟨z, hzS, w, hwS, rfl, hy, hgt⟩

/-- For any non-increasing subset $S \subseteq (E[\leq])^2$, the vertical multi-valued fiber locus
`multiFstFiber E S` is Lindelöf. -/
theorem isLindelof_multiFstFiber_of_nonincreasing {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal) :
    IsLindelof (multiFstFiber E S) :=
  isLindelof_fst_mem_of_countable (countable_multiFst_of_nonincreasing hS)
    fun _ hz ↦ fst_mem_multiFst_of_mem_multiFstFiber hz

/-- For any non-increasing subset $S \subseteq (E[\leq])^2$, the horizontal multi-valued fiber
locus `multiSndFiber E S` is Lindelöf. -/
theorem isLindelof_multiSndFiber_of_nonincreasing {E : Set ℝ} {S : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal) :
    IsLindelof (multiSndFiber E S) :=
  isLindelof_snd_mem_of_countable (countable_multiSnd_of_nonincreasing hS)
    fun _ hz ↦ snd_mem_multiSnd_of_mem_multiSndFiber hz

/-- For any non-increasing subset $S \subseteq (E[\leq])^2$ disjoint from a closed set $B$, the
union $L = L_1 \cup L_2$ (`multiFstFiber E S ∪ multiSndFiber E S`) has the covering property with
respect to $B$. -/
theorem hasCoveringProperty_multiFiber_union_of_nonincreasing {E : Set ℝ}
    {S B : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal)
    (hB : IsClosed B) (hdisj : Disjoint S B) :
    HasCoveringProperty (multiFstFiber E S ∪ multiSndFiber E S) B := by
  have h₁ : HasCoveringProperty (multiFstFiber E S) B :=
    IsLindelof.hasCoveringProperty_sorgenfreySquare
      (isLindelof_multiFstFiber_of_nonincreasing hS) hB (hdisj.mono_left fun _ hz ↦ hz.1)
  have h₂ : HasCoveringProperty (multiSndFiber E S) B :=
    IsLindelof.hasCoveringProperty_sorgenfreySquare
      (isLindelof_multiSndFiber_of_nonincreasing hS) hB (hdisj.mono_left fun _ hz ↦ hz.1)
  exact h₁.union h₂

/-- Removing the multi-valued fiber union $L_1 \cup L_2$ from any non-increasing subset
$S \subseteq (E[\leq])^2$ yields the Sorgenfrey graph `sorgenfreyGraph hDE g hgE` of a strictly
decreasing function $g : D \to \mathbb{R}$ with $D \subseteq E$ and $g(D) \subseteq E$. -/
theorem exists_strictAnti_graph_sdiff_multiFiber_of_nonincreasing {E : Set ℝ}
    {S : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal) :
    ∃ (D : Set ℝ) (hDE : D ⊆ E) (g : D → ℝ) (hgE : ∀ x : D, g x ∈ E),
      StrictAnti g ∧
        S \ (multiFstFiber E S ∪ multiSndFiber E S) = sorgenfreyGraph hDE g hgE := by
  classical
  let K : Set (SorgenfreySquare E) := S \ (multiFstFiber E S ∪ multiSndFiber E S)
  have hK_fst_inj : ∀ z₁ ∈ K, ∀ z₂ ∈ K, z₁.1.valReal = z₂.1.valReal → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hx
    by_contra hne
    exact hz₁.2 (Or.inl ⟨hz₁.1, z₂, hz₂.1, Ne.symm hne, hx.symm⟩)
  have hK_snd_ne : ∀ z₁ ∈ K, ∀ z₂ ∈ K, z₁.1.valReal < z₂.1.valReal →
      z₂.2.valReal ≠ z₁.2.valReal := by
    intro z₁ hz₁ z₂ hz₂ hlt hy
    have hne : z₂ ≠ z₁ := fun heq ↦ ne_of_lt hlt (congrArg (fun z ↦ z.1.valReal) heq).symm
    exact hz₁.2 (Or.inr ⟨hz₁.1, z₂, hz₂.1, hne, hy⟩)
  let D : Set ℝ := (fun z : SorgenfreySquare E ↦ z.1.valReal) '' K
  have hDE : D ⊆ E := by
    rintro _ ⟨z, _, rfl⟩
    exact z.1.valReal_mem
  let pt : D → SorgenfreySquare E := fun x ↦ x.2.choose
  have hptK : ∀ x : D, pt x ∈ K := fun x ↦ x.2.choose_spec.1
  have hpt₁ : ∀ x : D, (pt x).1.valReal = x.1 := fun x ↦ x.2.choose_spec.2
  let g : D → ℝ := fun x ↦ (pt x).2.valReal
  have hgE : ∀ x : D, g x ∈ E := fun x ↦ (pt x).2.valReal_mem
  have hg_anti : StrictAnti g := by
    intro x₁ x₂ hlt
    have hxlt : (pt x₁).1.valReal < (pt x₂).1.valReal := by
      rw [hpt₁ x₁, hpt₁ x₂]
      exact hlt
    have hle : g x₂ ≤ g x₁ := hS (pt x₁) (hptK x₁).1 (pt x₂) (hptK x₂).1 hxlt
    exact lt_of_le_of_ne hle (hK_snd_ne (pt x₁) (hptK x₁) (pt x₂) (hptK x₂) hxlt)
  refine ⟨D, hDE, g, hgE, hg_anti, ?_⟩
  ext z
  rw [mem_sorgenfreyGraph_iff]
  constructor
  · intro hzK
    let x : D := ⟨z.1.valReal, ⟨z, hzK, rfl⟩⟩
    have hzpt : z = pt x := hK_fst_inj z hzK (pt x) (hptK x) (hpt₁ x).symm
    exact ⟨x, rfl, congrArg (fun w ↦ w.2.valReal) hzpt⟩
  · rintro ⟨x, hx, hy⟩
    have hzpt : z = pt x :=
      Prod.ext (SorgenfreySubspace.valReal_injective (hx.trans (hpt₁ x).symm))
        (SorgenfreySubspace.valReal_injective hy)
    exact hzpt ▸ hptK x

private lemma countable_sorgenfreyGraph {E D : Set ℝ} {hDE : D ⊆ E} {g : D → ℝ}
    {hgE : ∀ x : D, g x ∈ E} (hD : D.Countable) :
    (sorgenfreyGraph hDE g hgE).Countable := by
  have : Countable D := hD.to_subtype
  have hrange : sorgenfreyGraph hDE g hgE =
      Set.range (fun x : D ↦ (mkOfMem x.1 (hDE x.2), mkOfMem (g x) (hgE x))) := by
    ext z
    rw [mem_sorgenfreyGraph_iff, Set.mem_range]
    refine exists_congr fun x ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (Prod.ext (SorgenfreySubspace.valReal_injective h₁)
        (SorgenfreySubspace.valReal_injective h₂)).symm
    · rw [← h]
      exact ⟨rfl, rfl⟩
  rw [hrange]
  exact Set.countable_range _

/-- If every subset $D \subseteq E$ admitting a strictly decreasing map into $E$ is countable, then
for every non-increasing subset $S \subseteq (E[\leq])^2$, the single-valued residual
`S \ (multiFstFiber E S ∪ multiSndFiber E S)` is countable. -/
theorem countable_sdiff_multiFiber_of_nonincreasing {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable)
    {S : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal) :
    (S \ (multiFstFiber E S ∪ multiSndFiber E S)).Countable := by
  rcases exists_strictAnti_graph_sdiff_multiFiber_of_nonincreasing hS with
    ⟨D, hDE, g, hgE, hg_anti, hKeq⟩
  rw [hKeq]
  exact countable_sorgenfreyGraph (hE D hDE g hgE hg_anti)

/-- Under the hypothesis that $E$ admits no uncountable strictly decreasing self-maps, the
single-valued residual `S \ (multiFstFiber E S ∪ multiSndFiber E S)` of any non-increasing subset
$S$ disjoint from a closed set $B$ has the covering property with respect to $B$. -/
theorem hasCoveringProperty_sdiff_multiFiber_of_nonincreasing {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable)
    {S B : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal)
    (hB : IsClosed B) (hdisj : Disjoint S B) :
    HasCoveringProperty (S \ (multiFstFiber E S ∪ multiSndFiber E S)) B :=
  Set.Countable.hasCoveringProperty_sorgenfreySquare
    (countable_sdiff_multiFiber_of_nonincreasing hE hS) hB (hdisj.mono_left Set.sdiff_subset)

/-- Under the hypothesis that $E$ admits no uncountable strictly decreasing self-maps, every
non-increasing subset $S \subseteq (E[\leq])^2$ disjoint from a closed set $B$ has the covering
property with respect to $B$. -/
theorem hasCoveringProperty_of_nonincreasing {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable)
    {S B : Set (SorgenfreySquare E)}
    (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal)
    (hB : IsClosed B) (hdisj : Disjoint S B) :
    HasCoveringProperty S B := by
  have hsub : multiFstFiber E S ∪ multiSndFiber E S ⊆ S :=
    Set.union_subset (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.1)
  rw [← Set.union_sdiff_cancel hsub]
  exact (hasCoveringProperty_multiFiber_union_of_nonincreasing hS hB hdisj).union
    (hasCoveringProperty_sdiff_multiFiber_of_nonincreasing hE hS hB hdisj)

/-- Each rational anti-diagonal slice `antidiagSlice E A₁ nIdx q` has the covering property with
respect to a closed set $B$ whenever $A_1 \subseteq \overline{B}^E$, $A_1$ is disjoint from $B$ via
the basic neighborhoods of radii $\frac{1}{\mathrm{nIdx}(z) + 1}$, and $E$ admits no uncountable
strictly decreasing self-maps. -/
theorem hasCoveringProperty_antidiagSlice {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable)
    {A₁ B : Set (SorgenfreySquare E)} {nIdx : SorgenfreySquare E → ℕ}
    (hA₁ : A₁ ⊆ euclideanClosureInSquare E B) (hB : IsClosed B)
    (hnIdx : ∀ z ∈ A₁,
      Disjoint (sorgenfreySquareBasicNhds E z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B)
    (q : ℚ) :
    HasCoveringProperty (antidiagSlice E A₁ nIdx q) B := by
  have hdisj_slice : Disjoint (antidiagSlice E A₁ nIdx q) B := by
    refine Set.disjoint_left.mpr fun z hzS hzB ↦ ?_
    have hzU : z ∈ sorgenfreySquareBasicNhds E z.valRealPair (1 / ((nIdx z : ℝ) + 1)) :=
      mem_sorgenfreySquareBasicNhds_self z (by positivity)
    exact Set.disjoint_left.mp (hnIdx z hzS.1) hzU hzB
  exact hasCoveringProperty_of_nonincreasing hE
    (fun _ hz₁ _ hz₂ hx ↦ antidiagSlice_snd_le_of_fst_lt hA₁ hnIdx hz₁ hz₂ hx) hB hdisj_slice

/-- Under the hypothesis that $E$ admits no uncountable strictly decreasing self-maps, for any
closed set $B \subseteq (E[\leq])^2$ and any subset $A$ disjoint from $B$, the interior Euclidean
closure piece $A_1 = A \cap \overline{B}^E$ (`A ∩ euclideanClosureInSquare E B`) has the covering
property with respect to $B$. -/
theorem hasCoveringProperty_inter_euclideanClosureInSquare {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable)
    {A B : Set (SorgenfreySquare E)} (hB : IsClosed B) (hdisj : Disjoint A B) :
    HasCoveringProperty (A ∩ euclideanClosureInSquare E B) B := by
  rcases exists_radius_nat_disjoint_of_isClosed hB
    (hdisj.mono_left (Set.inter_subset_left : A ∩ euclideanClosureInSquare E B ⊆ A)) with
      ⟨nIdx, hnIdx⟩
  rw [← iUnion_antidiagSlice_eq E (A ∩ euclideanClosureInSquare E B) nIdx]
  exact HasCoveringProperty.iUnion_countable fun q ↦
    hasCoveringProperty_antidiagSlice hE Set.inter_subset_right hB hnIdx q

/-! ### Przymusiński's Covering Lemma, Normality of $(E[\leq])^2$, and Entangled Specializations -/

/-- If every subset $D \subseteq E$ admitting a strictly decreasing map into $E$ is countable, then
every subset $A \subseteq (E[\leq])^2$ disjoint from a closed set $B \subseteq (E[\leq])^2$ has the
covering property with respect to $B$. -/
theorem hasCoveringProperty_of_forall_strictAnti_countable {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable)
    {A B : Set (SorgenfreySquare E)} (hB : IsClosed B) (hdisj : Disjoint A B) :
    HasCoveringProperty A B := by
  rw [← inter_euclideanClosureInSquare_union_sdiff A B]
  exact (hasCoveringProperty_inter_euclideanClosureInSquare hE hB hdisj).union
    hasCoveringProperty_sdiff_euclideanClosureInSquare

/-- **Przymusiński's anti-diagonal lemma, Part (1)**: given disjoint closed subsets $A, B$ of
`SorgenfreySquare X`, an open cover $\mathcal{A}$ of $A$, and basic Sorgenfrey neighborhood radii
$\frac{1}{\mathrm{nIdx}(z) + 1}$ disjoint from $B$ on $B^c$, the interior Euclidean closure piece
$A_1 = A \cap \overline{B}^E$ equals $\bigcup_{q \in \mathbb{Q}} A_q$, and each slice $A_q$
splits into $G_q \cup L_q$ (disjointly) where $G_q$ is the graph of a strictly decreasing partial
map into $X$ and $L_q$ is covered by countably many open sets from $\mathcal{A}$. -/
theorem lem_przymusinski_part1 {X : Set ℝ} {A B : Set (SorgenfreySquare X)}
    (hdisj : Disjoint A B)
    {𝒜 : Set (Set (SorgenfreySquare X))} (h𝒜_open : ∀ U ∈ 𝒜, IsOpen U)
    (h𝒜_cov : A ⊆ ⋃ U ∈ 𝒜, U) {nIdx : SorgenfreySquare X → ℕ}
    (hnIdx : ∀ z ∈ Bᶜ,
      Disjoint (sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B) :
    let A₁ : Set (SorgenfreySquare X) := A ∩ euclideanClosureInSquare X B
    (⋃ q : ℚ, antidiagSlice X A₁ nIdx q) = A₁ ∧
      ∀ q : ℚ, ∃ G_q L_q : Set (SorgenfreySquare X),
        antidiagSlice X A₁ nIdx q = G_q ∪ L_q ∧ Disjoint G_q L_q ∧
        (∃ (D : Set ℝ) (hDX : D ⊆ X) (g : D → ℝ) (hgX : ∀ x : D, g x ∈ X),
          StrictAnti g ∧ G_q = sorgenfreyGraph hDX g hgX) ∧
        (∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ L_q ⊆ ⋃ U ∈ 𝒞, U) := by
  intro A₁
  refine ⟨iUnion_antidiagSlice_eq X A₁ nIdx, fun q ↦ ?_⟩
  let S : Set (SorgenfreySquare X) := antidiagSlice X A₁ nIdx q
  have hnIdx_A₁ : ∀ z ∈ A₁,
      Disjoint (sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B :=
    fun z hz ↦ hnIdx z (Disjoint.subset_compl_right hdisj hz.1)
  have hS_noninc : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      z₁.1.valReal < z₂.1.valReal → z₂.2.valReal ≤ z₁.2.valReal :=
    fun _ hz₁ _ hz₂ hx ↦
      antidiagSlice_snd_le_of_fst_lt Set.inter_subset_right hnIdx_A₁ hz₁ hz₂ hx
  let L_q : Set (SorgenfreySquare X) := multiFstFiber X S ∪ multiSndFiber X S
  let G_q : Set (SorgenfreySquare X) := S \ L_q
  have hL_sub : L_q ⊆ S :=
    Set.union_subset (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.1)
  have hL_lind : IsLindelof L_q :=
    (isLindelof_multiFstFiber_of_nonincreasing hS_noninc).union
      (isLindelof_multiSndFiber_of_nonincreasing hS_noninc)
  have hL_cov_𝒜 : L_q ⊆ ⋃ U : 𝒜, U.1 := by
    intro z hz
    rcases Set.mem_iUnion₂.mp
      (h𝒜_cov (Set.inter_subset_left (antidiagSlice_subset (hL_sub hz)))) with ⟨U, hU, hzU⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hzU⟩
  obtain ⟨r, hr_cnt, hr_cov⟩ :=
    hL_lind.elim_countable_subcover (fun U : 𝒜 ↦ U.1) (fun U ↦ h𝒜_open U.1 U.2) hL_cov_𝒜
  refine ⟨G_q, L_q, (Set.sdiff_union_of_subset hL_sub).symm, disjoint_sdiff_self_left,
    exists_strictAnti_graph_sdiff_multiFiber_of_nonincreasing hS_noninc,
    Subtype.val '' r, Subtype.coe_image_subset 𝒜 r, hr_cnt.image Subtype.val, ?_⟩
  simpa only [Set.biUnion_image] using hr_cov

private lemma hasCoveringProperty_of_countable_subcover {Y : Type*} [TopologicalSpace Y]
    {S B : Set Y} {𝒜 : Set (Set Y)} (h𝒜 : ∀ U ∈ 𝒜, IsOpen U ∧ closure U ∩ B = ∅)
    {𝒞 : Set (Set Y)} (h𝒞_sub : 𝒞 ⊆ 𝒜) (h𝒞_cnt : 𝒞.Countable) (hS_cov : S ⊆ ⋃ U ∈ 𝒞, U) :
    HasCoveringProperty S B := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
  · simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hS_cov
    rw [hS_cov]
    exact hasCoveringProperty_empty_left B
  · obtain ⟨U_seq, rfl⟩ := h𝒞_cnt.exists_eq_range h𝒞_ne
    refine ⟨U_seq, fun x hx ↦ ?_, fun n ↦ h𝒜 (U_seq n) (h𝒞_sub ⟨n, rfl⟩)⟩
    rcases Set.mem_iUnion₂.mp (hS_cov hx) with ⟨V, ⟨n, rfl⟩, hxV⟩
    exact Set.mem_iUnion.mpr ⟨n, hxV⟩

/-- **Przymusiński's anti-diagonal lemma, Part (2)**: if for every pair of disjoint closed sets
$A, B \subseteq (X[\leq])^2$ there exist a closure-disjoint open cover $\mathcal{A}$ of $A$
($\overline{U} \cap B = \emptyset$ for all $U \in \mathcal{A}$) and a basic neighborhood radius
assignment $\mathrm{nIdx}$ on $B^c$ such that in every rational anti-diagonal slice decomposition
$A_q = G \cup L$ with $G$ a strictly decreasing graph and $L$ countably covered by $\mathcal{A}$,
$G$ is also countably covered by $\mathcal{A}$, then `SorgenfreySquare X` is normal. -/
theorem normalSpace_of_przymusinski_covering {X : Set ℝ}
    (hcov : ∀ A B : Set (SorgenfreySquare X), IsClosed A → IsClosed B → Disjoint A B →
      ∃ (𝒜 : Set (Set (SorgenfreySquare X))) (nIdx : SorgenfreySquare X → ℕ),
        (∀ U ∈ 𝒜, IsOpen U ∧ closure U ∩ B = ∅) ∧
        A ⊆ ⋃ U ∈ 𝒜, U ∧
        (∀ z ∈ Bᶜ,
          Disjoint (sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B) ∧
        (∀ (q : ℚ) (G L : Set (SorgenfreySquare X))
          (D : Set ℝ) (hDX : D ⊆ X) (g : D → ℝ) (hgX : ∀ x : D, g x ∈ X),
          StrictAnti g →
          antidiagSlice X (A ∩ euclideanClosureInSquare X B) nIdx q = G ∪ L →
          G = sorgenfreyGraph hDX g hgX →
          (∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ L ⊆ ⋃ U ∈ 𝒞, U) →
          ∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ G ⊆ ⋃ U ∈ 𝒞, U)) :
    NormalSpace (SorgenfreySquare X) where
  normal A B hA hB hdisj := by
    have hdir : ∀ ⦃M N : Set (SorgenfreySquare X)⦄,
        IsClosed M → IsClosed N → Disjoint M N → HasCoveringProperty M N := by
      intro M N hM hN hMN
      obtain ⟨𝒜, nIdx, h𝒜_cl, h𝒜_cov, hnIdx, hG_cov⟩ := hcov M N hM hN hMN
      rw [← inter_euclideanClosureInSquare_union_sdiff M N]
      refine HasCoveringProperty.union ?_ hasCoveringProperty_sdiff_euclideanClosureInSquare
      obtain ⟨h_union, h_part⟩ :=
        lem_przymusinski_part1 hMN (fun U hU ↦ (h𝒜_cl U hU).1) h𝒜_cov hnIdx
      rw [← h_union]
      refine HasCoveringProperty.iUnion_countable fun q ↦ ?_
      obtain ⟨G_q, L_q, hEq, _, ⟨D, hDX, g, hgX, hg_anti, hGeq⟩, hL_cov⟩ := h_part q
      obtain ⟨𝒞_G, h𝒞G_sub, h𝒞G_cnt, hG_sub⟩ :=
        hG_cov q G_q L_q D hDX g hgX hg_anti hEq hGeq hL_cov
      obtain ⟨𝒞_L, h𝒞L_sub, h𝒞L_cnt, hL_sub⟩ := hL_cov
      rw [hEq]
      exact (hasCoveringProperty_of_countable_subcover h𝒜_cl h𝒞G_sub h𝒞G_cnt hG_sub).union
        (hasCoveringProperty_of_countable_subcover h𝒜_cl h𝒞L_sub h𝒞L_cnt hL_sub)
    exact (separatedNhds_iff_hasCoveringProperty (A := A) (B := B)).mpr
      ⟨hdir hA hB hdisj, hdir hB hA hdisj.symm⟩

private lemma not_normalSpace_sorgenfreySquare_univ_via_plane :
    ¬ NormalSpace (SorgenfreySquare Set.univ) := by
  intro hnorm
  have him : TopologicalSpace.SorgenfreyLine.ofReal '' Set.univ = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x.toReal, trivial,
      TopologicalSpace.SorgenfreyLine.ofReal_toReal x⟩⟩
  let e : SorgenfreySubspace Set.univ ≃ₜ TopologicalSpace.SorgenfreyLine :=
    ((SorgenfreySubspace.homeomorphImage Set.univ).trans (Homeomorph.setCongr him)).trans
      (Homeomorph.Set.univ TopologicalSpace.SorgenfreyLine)
  have hprod : NormalSpace (TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine) :=
    (Homeomorph.prodCongr e e).normalSpace
  exact TopologicalSpace.SorgenfreyLine.not_normalSpace_prod hprod

/-- Refutation of the literal fixed-pair reading of Przymusiński's Lemma Part (2): without
universally quantifying over all disjoint closed pairs $(A, B) \subseteq (X[\leq])^2$, fixing
$X = \mathbb{R}$ (`Set.univ`) with $A = B = \emptyset$ and $\mathcal{A} = \emptyset$ trivially
covers every $G_q$ by countably many sets of $\mathcal{A}$, yet
`¬ NormalSpace (SorgenfreySquare Set.univ)`. -/
theorem not_lem_przymusinski_literal_part2 :
    ¬ (∀ (X : Set ℝ) (A B : Set (SorgenfreySquare X)),
        IsClosed A → IsClosed B → Disjoint A B →
        ∀ (𝒜 : Set (Set (SorgenfreySquare X))),
          (∀ U ∈ 𝒜, IsOpen U ∧ closure U ∩ B = ∅) → A ⊆ ⋃ U ∈ 𝒜, U →
          ∀ (nIdx : SorgenfreySquare X → ℕ),
            (∀ z ∈ Bᶜ, Disjoint
              (sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B) →
            (∀ (q : ℚ) (G L : Set (SorgenfreySquare X))
              (D : Set ℝ) (hDX : D ⊆ X) (g : D → ℝ) (hgX : ∀ x : D, g x ∈ X),
              StrictAnti g →
              antidiagSlice X (A ∩ euclideanClosureInSquare X B) nIdx q = G ∪ L →
              G = sorgenfreyGraph hDX g hgX →
              (∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ L ⊆ ⋃ U ∈ 𝒞, U) →
              ∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ G ⊆ ⋃ U ∈ 𝒞, U) →
            NormalSpace (SorgenfreySquare X)) := by
  intro h
  refine not_normalSpace_sorgenfreySquare_univ_via_plane
    (h Set.univ ∅ ∅ isClosed_empty isClosed_empty (disjoint_bot_left : Disjoint ∅ _) ∅
      (fun _ hU ↦ absurd hU (Set.notMem_empty _)) (by simp) (fun _ ↦ 0)
      (fun _ _ ↦ (disjoint_bot_right : Disjoint _ ∅)) ?_)
  intro q G _ _ _ _ _ _ hEq _ _
  have hslice_empty : antidiagSlice Set.univ
      ((∅ : Set (SorgenfreySquare Set.univ)) ∩ euclideanClosureInSquare Set.univ ∅)
      (fun _ ↦ 0) q = ∅ := by
    ext z
    simp
  rw [hslice_empty] at hEq
  have hG_empty : G = ∅ := Set.eq_empty_of_subset_empty (hEq ▸ Set.subset_union_left)
  exact ⟨∅, Set.Subset.rfl, Set.countable_empty, by simp [hG_empty]⟩

/-- Even with universal quantification over all disjoint closed pairs $(A, B)$, omitting the
closure-disjointness condition $\overline{U} \cap B = \emptyset$ for $U \in \mathcal{A}$ renders
Part (2) false on $X = \mathbb{R}$ (`Set.univ`), witnessed by taking $\mathcal{A} = \{X^2\}$. -/
theorem not_lem_przymusinski_without_closure_disjoint :
    ¬ (∀ (X : Set ℝ),
        (∀ A B : Set (SorgenfreySquare X), IsClosed A → IsClosed B → Disjoint A B →
          ∃ (𝒜 : Set (Set (SorgenfreySquare X))) (nIdx : SorgenfreySquare X → ℕ),
            (∀ U ∈ 𝒜, IsOpen U) ∧ A ⊆ ⋃ U ∈ 𝒜, U ∧
            (∀ z ∈ Bᶜ, Disjoint
              (sorgenfreySquareBasicNhds X z.valRealPair (1 / ((nIdx z : ℝ) + 1))) B) ∧
            (∀ (q : ℚ) (G L : Set (SorgenfreySquare X))
              (D : Set ℝ) (hDX : D ⊆ X) (g : D → ℝ) (hgX : ∀ x : D, g x ∈ X),
              StrictAnti g →
              antidiagSlice X (A ∩ euclideanClosureInSquare X B) nIdx q = G ∪ L →
              G = sorgenfreyGraph hDX g hgX →
              (∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ L ⊆ ⋃ U ∈ 𝒞, U) →
              ∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ G ⊆ ⋃ U ∈ 𝒞, U)) →
        NormalSpace (SorgenfreySquare X)) := by
  intro h
  refine not_normalSpace_sorgenfreySquare_univ_via_plane (h Set.univ fun A B _ hB _ ↦ ?_)
  obtain ⟨nIdx, hnIdx⟩ :=
    exists_radius_nat_disjoint_of_isClosed hB (disjoint_compl_left : Disjoint Bᶜ B)
  refine ⟨{Set.univ}, nIdx, fun U hU ↦ hU ▸ isOpen_univ, ?_, hnIdx, ?_⟩
  · intro z _
    exact Set.mem_iUnion₂.mpr ⟨Set.univ, rfl, Set.mem_univ z⟩
  · intro _ G _ _ _ _ _ _ _ _ _
    exact ⟨{Set.univ}, Set.Subset.rfl, Set.countable_singleton _, fun z _ ↦
      Set.mem_iUnion₂.mpr ⟨Set.univ, rfl, Set.mem_univ z⟩⟩

/-- **Normality of the Sorgenfrey square without uncountable decreasing maps**: if $E \subseteq
\mathbb{R}$ admits no uncountable strictly decreasing self-maps (for every $D \subseteq E$ and
strictly decreasing $g : D \to \mathbb{R}$ with $g(D) \subseteq E$, $D$ is countable), then
`SorgenfreySquare E` is a normal topological space. -/
theorem normalSpace_sorgenfreySquare_of_forall_strictAnti_countable {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable) :
    NormalSpace (SorgenfreySquare E) := by
  refine normalSpace_of_przymusinski_covering fun A B _ hB hdisj ↦ ?_
  obtain ⟨nIdx, hnIdx⟩ :=
    exists_radius_nat_disjoint_of_isClosed hB (disjoint_compl_left : Disjoint Bᶜ B)
  let 𝒜 : Set (Set (SorgenfreySquare E)) :=
    {U : Set (SorgenfreySquare E) | IsOpen U ∧ closure U ∩ B = ∅}
  have h𝒜_cov : A ⊆ ⋃ U ∈ 𝒜, U := by
    intro a haA
    let U : Set (SorgenfreySquare E) :=
      sorgenfreySquareBasicNhds E a.valRealPair (1 / ((nIdx a : ℝ) + 1))
    have hU_mem : U ∈ 𝒜 := by
      refine ⟨isOpen_sorgenfreySquareBasicNhds _ _ _, ?_⟩
      rw [(isClosed_sorgenfreySquareBasicNhds _ _ _).closure_eq]
      exact Set.disjoint_iff_inter_eq_empty.mp
        (hnIdx a (Disjoint.subset_compl_right hdisj haA))
    exact Set.mem_iUnion₂.mpr
      ⟨U, hU_mem, mem_sorgenfreySquareBasicNhds_self a (by positivity)⟩
  refine ⟨𝒜, nIdx, fun _ hU ↦ hU, h𝒜_cov, hnIdx, ?_⟩
  intro q G _ D hDX g hgX hg_anti hEq hG_eq _
  have hG_cnt : G.Countable := hG_eq ▸ countable_sorgenfreyGraph (hE D hDX g hgX hg_anti)
  have hG_cov : G ⊆ ⋃ U : 𝒜, U.1 := by
    intro z hz
    have hzA : z ∈ A :=
      (Set.inter_subset_left (antidiagSlice_subset (hEq ▸ Set.subset_union_left hz)))
    rcases Set.mem_iUnion₂.mp (h𝒜_cov hzA) with ⟨U, hU, hzU⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hzU⟩
  obtain ⟨r, hr_cnt, hr_cov⟩ :=
    hG_cnt.isLindelof.elim_countable_subcover (fun U : 𝒜 ↦ U.1) (fun U ↦ U.2.1) hG_cov
  refine ⟨Subtype.val '' r, Subtype.coe_image_subset 𝒜 r, hr_cnt.image Subtype.val, ?_⟩
  simpa only [Set.biUnion_image] using hr_cov

/-- A subset $E \subseteq \mathbb{R}$ admits **no uncountable non-identity strictly monotone maps**
into itself if for every subset $D \subseteq E$ and map $g : D \to \mathbb{R}$ with
$g(D) \subseteq E$, whenever $g$ is strictly decreasing or $g$ is strictly increasing with
$g(x) \neq x$ for all $x \in D$, the domain $D$ is countable. -/
def HasNoUncountableNonIdMonotone (E : Set ℝ) : Prop :=
  ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) →
    (StrictAnti g ∨ (StrictMono g ∧ ∀ x : D, g x ≠ x.1)) → D.Countable

lemma hasNoUncountableNonIdMonotone_def (E : Set ℝ) :
    HasNoUncountableNonIdMonotone E =
      (∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) →
        (StrictAnti g ∨ (StrictMono g ∧ ∀ x : D, g x ≠ x.1)) → D.Countable) := by
  exact Eq.refl _

@[simp, grind =] lemma hasNoUncountableNonIdMonotone_iff {E : Set ℝ} :
    HasNoUncountableNonIdMonotone E ↔
      ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) →
        (StrictAnti g ∨ (StrictMono g ∧ ∀ x : D, g x ≠ x.1)) → D.Countable := Iff.rfl

/-- Every countable subset $E \subseteq \mathbb{R}$ satisfies `HasNoUncountableNonIdMonotone E`. -/
theorem hasNoUncountableNonIdMonotone_of_countable {E : Set ℝ} (hE : E.Countable) :
    HasNoUncountableNonIdMonotone E :=
  fun _ hDE _ _ _ ↦ hE.mono hDE

/-- The entire real line $\mathbb{R}$ (`Set.univ`) fails `HasNoUncountableNonIdMonotone`, witnessed
by negation $x \mapsto -x$ on $\mathbb{R}$. -/
theorem not_hasNoUncountableNonIdMonotone_univ : ¬ HasNoUncountableNonIdMonotone Set.univ := by
  intro h
  have hcnt : (Set.univ : Set ℝ).Countable :=
    h Set.univ Subset.rfl (fun x : (Set.univ : Set ℝ) ↦ -x.1) (fun _ ↦ trivial)
      (Or.inl fun _ _ hlt ↦ neg_lt_neg hlt)
  have hunc : ¬ (Set.univ : Set ℝ).Countable := fun hc ↦
    not_isLambdaSet_univ (Set.Countable.isLambdaSet hc)
  exact hunc hcnt

/-- Every $2$-entangled subset $E \subseteq \mathbb{R}$ satisfies
`HasNoUncountableNonIdMonotone E`. -/
theorem hasNoUncountableNonIdMonotone_of_isTwoEntangled {E : Set ℝ} (hE : IsNEntangled 2 E) :
    HasNoUncountableNonIdMonotone E := by
  rintro D hDE g hgE (hg_anti | ⟨hg_mono, hne⟩)
  · exact hE.countable_of_strictAnti hDE g hgE hg_anti
  · have hnonfix : {x : D | g x ≠ x.1}.Countable :=
      hE.countable_nonfixed_of_strictMono hDE g hgE hg_mono
    have huniv : ({x : D | g x ≠ x.1} : Set D) = Set.univ :=
      Set.eq_univ_of_forall hne
    have : Countable D := Set.countable_univ_iff.mp (huniv ▸ hnonfix)
    exact Set.to_countable D

/-- Every entangled subset $E \subseteq \mathbb{R}$ satisfies `HasNoUncountableNonIdMonotone E`. -/
theorem hasNoUncountableNonIdMonotone_of_isEntangled {E : Set ℝ} (hE : IsEntangled E) :
    HasNoUncountableNonIdMonotone E :=
  hasNoUncountableNonIdMonotone_of_isTwoEntangled (isEntangled_iff.mp hE 2)

/-- If $E \subseteq \mathbb{R}$ satisfies `HasNoUncountableNonIdMonotone E`, then the Sorgenfrey
square `SorgenfreySquare E` is normal. -/
theorem normalSpace_sorgenfreySquare_of_no_uncountable_nonid_monotone {E : Set ℝ}
    (hE : HasNoUncountableNonIdMonotone E) :
    NormalSpace (SorgenfreySquare E) :=
  normalSpace_sorgenfreySquare_of_forall_strictAnti_countable
    fun D hDE g hgE hg ↦ hE D hDE g hgE (Or.inl hg)

/-- If every strictly decreasing or strictly increasing self-map defined on a subset $D \subseteq E$
has countable domain, then `SorgenfreySquare E` is normal. -/
theorem normalSpace_sorgenfreySquare_of_forall_strictAnti_or_strictMono_countable {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) →
      (StrictAnti g ∨ StrictMono g) → D.Countable) :
    NormalSpace (SorgenfreySquare E) :=
  normalSpace_sorgenfreySquare_of_forall_strictAnti_countable
    fun D hDE g hgE hg ↦ hE D hDE g hgE (Or.inl hg)

/-- For every $2$-entangled subset $E \subseteq \mathbb{R}$, the Sorgenfrey square
`SorgenfreySquare E` is normal. -/
theorem normalSpace_sorgenfreySquare_of_isTwoEntangled {E : Set ℝ} (hE : IsNEntangled 2 E) :
    NormalSpace (SorgenfreySquare E) :=
  normalSpace_sorgenfreySquare_of_no_uncountable_nonid_monotone
    (hasNoUncountableNonIdMonotone_of_isTwoEntangled hE)

/-- For every entangled subset $E \subseteq \mathbb{R}$, the Sorgenfrey square `SorgenfreySquare E`
is normal. -/
theorem normalSpace_sorgenfreySquare_of_isEntangled {E : Set ℝ} (hE : IsEntangled E) :
    NormalSpace (SorgenfreySquare E) :=
  normalSpace_sorgenfreySquare_of_isTwoEntangled (isEntangled_iff.mp hE 2)

/-- If $E \subseteq \mathbb{R}$ admits no uncountable strictly decreasing self-maps, then
`SorgenfreySquare E` is pseudonormal. -/
theorem isPseudonormalSpace_sorgenfreySquare_of_forall_strictAnti_countable {E : Set ℝ}
    (hE : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable) :
    IsPseudonormalSpace (SorgenfreySquare E) := by
  have : NormalSpace (SorgenfreySquare E) :=
    normalSpace_sorgenfreySquare_of_forall_strictAnti_countable hE
  exact IsPseudonormalSpace.of_normalSpace (SorgenfreySquare E)

/-- For every $2$-entangled subset $E \subseteq \mathbb{R}$, the Sorgenfrey square
`SorgenfreySquare E` is pseudonormal. -/
theorem isPseudonormalSpace_sorgenfreySquare_of_isTwoEntangled {E : Set ℝ}
    (hE : IsNEntangled 2 E) :
    IsPseudonormalSpace (SorgenfreySquare E) := by
  have : NormalSpace (SorgenfreySquare E) :=
    normalSpace_sorgenfreySquare_of_isTwoEntangled hE
  exact IsPseudonormalSpace.of_normalSpace (SorgenfreySquare E)

end Papers.arxiv_2511_12327
