module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2509_24173.Defs

/-!
# Orthogonal Subspace Decomposition of the Simplex Direction Space

This module formalizes the orthogonal decomposition of the probability simplex direction space
$\vec{\Delta}_w = \mathcal{H}_1 \oplus \mathcal{H}_2 \oplus \mathcal{H}_3$, the explicit orthogonal
projections $\Pi_1, \Pi_2, \Pi_3$, their evaluations on two-block mixtures $P^{(\alpha)}$, and their
dimensions and orthonormal basis Parseval identities from `arXiv:2509.24173v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_24173.directionSubspace`: the direction space
  $\vec{\Delta}_w = \{h \in \mathbb{R}^w \mid \sum_x h_x = 0\}$.
- `Papers.arxiv_2509_24173.subspaceH1`, `Papers.arxiv_2509_24173.subspaceH2`,
  `Papers.arxiv_2509_24173.subspaceH3`, `Papers.arxiv_2509_24173.vecH3`: the three mutually
  orthogonal subspaces $\mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3 \le \vec{\Delta}_w$.
- `Papers.arxiv_2509_24173.projH1`, `Papers.arxiv_2509_24173.projH2`,
  `Papers.arxiv_2509_24173.projH3`: the explicit orthogonal projections
  $\Pi_1, \Pi_2, \Pi_3 : \mathbb{R}^w \to \mathbb{R}^w$ onto $\mathcal{H}_1, \mathcal{H}_2,
  \mathcal{H}_3$, together with `projH3_of_mem_stdSimplex`, `projH1_sub_distPAlpha`,
  `projH2_sub_distPAlpha`, and `projH3_sub_distPAlpha`.
- `Papers.arxiv_2509_24173.onbH1`, `Papers.arxiv_2509_24173.onbH2`,
  `Papers.arxiv_2509_24173.unitVecH3`, `Papers.arxiv_2509_24173.onbH3`: orthonormal bases of
  $\mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3$ satisfying Parseval's identity with respect to
  $\Pi_1, \Pi_2, \Pi_3$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section I-C, eq. (3): `directionSubspace`,
  `finrank_directionSubspace`.
- Section V-C, eqs. (45)–(49) (`\label{eq:TanSpaceSubspace1}`–`\label{eq:DefPAlpha}`):
  `subspaceH1`, `subspaceH2`, `subspaceH3`, `vecH3`, `projH1`, `projH2`, `projH3`,
  `projH3_of_mem_stdSimplex`.
- Appendix C-F, eq. (92): `sum_sq_dotProduct_onbH1`,
  `sum_sq_dotProduct_onbH2`, `sq_dotProduct_unitVecH3`, `sum_sq_dotProduct_onbH3`.
- Appendix D-A, lines 1225, 1255, 1281: `projH1_sub_distPAlpha`, `projH2_sub_distPAlpha`,
  `projH3_sub_distPAlpha`.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2509_24173

/-! ### Partition of $\mathrm{Fin}\,w$ into Sensitive and Non-Sensitive Index Sets -/

private theorem sum_filter_lt_add_filter_le {w : ℕ} (v : ℕ) (f : Fin w → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), f x) =
      ∑ x : Fin w, f x := by
  have heq :
      Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1) =
        Finset.univ.filter (fun x : Fin w ↦ ¬ x.1 < v) := by ext x; simp
  rw [heq, Finset.sum_filter_add_sum_filter_not]

private theorem card_filter_lt_eq {w v : ℕ} (hvw : v ≤ w) :
    (Finset.univ.filter (fun x : Fin w ↦ x.1 < v)).card = v := by
  have heq :
      Finset.univ.filter (fun x : Fin w ↦ x.1 < v) =
        Finset.map (Fin.castLEEmb hvw) Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_le_eq {w v : ℕ} (hvw : v ≤ w) :
    (Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1)).card = w - v := by
  have hdisj :
      Disjoint (Finset.univ.filter (fun x : Fin w ↦ x.1 < v))
        (Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hunion :
      Finset.univ.filter (fun x : Fin w ↦ x.1 < v) ∪
        Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_lt_eq hvw] at hcard
  omega

private theorem sum_filter_lt_eq_sum_fin {w v : ℕ} (hvw : v ≤ w) (f : Fin w → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), f x =
      ∑ i : Fin v, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw⟩ := by
  have heq :
      Finset.univ.filter (fun x : Fin w ↦ x.1 < v) =
        Finset.map (Fin.castLEEmb hvw) Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  rw [heq, Finset.sum_map]
  rfl

private def nonSensEmb {w v : ℕ} (hvw : v ≤ w) : Fin (w - v) ↪ Fin w :=
  ⟨fun i ↦ ⟨v + i.1, by omega⟩, fun i j hij ↦ Fin.ext (by
    have hval : v + i.1 = v + j.1 := congrArg Fin.val hij
    omega)⟩

private theorem sum_filter_le_eq_sum_fin {w v : ℕ} (hvw : v ≤ w) (f : Fin w → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), f x =
      ∑ i : Fin (w - v), f ⟨v + i.1, by omega⟩ := by
  have heq :
      Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1) =
        Finset.map (nonSensEmb hvw) Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hx ↦ ⟨⟨x.1 - v, by omega⟩, Fin.ext ?_⟩, ?_⟩
    · change v + (x.1 - v) = x.1
      omega
    · rintro ⟨y, rfl⟩
      change v ≤ v + y.1
      omega
  rw [heq, Finset.sum_map]
  rfl

/-! ### Direction Space $\vec{\Delta}_w$ and Orthogonal Subspaces -/

/-- The direction space $\vec{\Delta}_w = \{h \in \mathbb{R}^w \mid \sum_{x=1}^w h_x = 0\}$ of the
probability simplex $\Delta_w$. -/
def directionSubspace (w : ℕ) : Submodule ℝ (Fin w → ℝ) where
  carrier := {h | ∑ x : Fin w, h x = 0}
  add_mem' {a b} ha hb := by
    change ∑ x : Fin w, (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change ∑ x : Fin w, c * a x = 0
    rw [← Finset.mul_sum, ha, mul_zero]

@[simp, grind =]
theorem mem_directionSubspace {w : ℕ} {h : Fin w → ℝ} :
    h ∈ directionSubspace w ↔ ∑ x : Fin w, h x = 0 :=
  Iff.rfl

/-- The difference $P - P'$ of any two probability distributions in the standard simplex
$\Delta_w$ lies in the direction space $\vec{\Delta}_w$. -/
theorem sub_mem_directionSubspace_of_mem_stdSimplex {w : ℕ} {P P' : Fin w → ℝ}
    (hP : P ∈ ({f : Fin w → ℝ | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1} : Set (Fin w → ℝ)))
    (hP' : P' ∈ ({f : Fin w → ℝ | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1} : Set (Fin w → ℝ))) :
    P - P' ∈ directionSubspace w := by
  rw [mem_directionSubspace]
  change ∑ x : Fin w, (P x - P' x) = 0
  rw [Finset.sum_sub_distrib, hP.2, hP'.2, sub_self]

/-- The sensitive zero-sum subspace
$\mathcal{H}_1 = \{h \in \mathbb{R}^w \mid (\forall x \ge v,\, h_x = 0) \land
\sum_{x < v} h_x = 0\}$. -/
def subspaceH1 (w v : ℕ) : Submodule ℝ (Fin w → ℝ) where
  carrier := {h | (∀ x : Fin w, v ≤ x.1 → h x = 0) ∧
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h x = 0}
  add_mem' {a b} ha hb := by
    refine ⟨fun x hx ↦ by simp [ha.1 x hx, hb.1 x hx], ?_⟩
    change ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha.2, hb.2, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    refine ⟨fun x hx ↦ by simp [ha.1 x hx], ?_⟩
    change ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), c * a x = 0
    rw [← Finset.mul_sum, ha.2, mul_zero]

@[simp, grind =]
theorem mem_subspaceH1 {w v : ℕ} {h : Fin w → ℝ} :
    h ∈ subspaceH1 w v ↔
      (∀ x : Fin w, v ≤ x.1 → h x = 0) ∧
        ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h x = 0 :=
  Iff.rfl

/-- The non-sensitive zero-sum subspace
$\mathcal{H}_2 = \{h \in \mathbb{R}^w \mid (\forall x < v,\, h_x = 0) \land
\sum_{x \ge v} h_x = 0\}$. -/
def subspaceH2 (w v : ℕ) : Submodule ℝ (Fin w → ℝ) where
  carrier := {h | (∀ x : Fin w, x.1 < v → h x = 0) ∧
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h x = 0}
  add_mem' {a b} ha hb := by
    refine ⟨fun x hx ↦ by simp [ha.1 x hx, hb.1 x hx], ?_⟩
    change ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha.2, hb.2, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    refine ⟨fun x hx ↦ by simp [ha.1 x hx], ?_⟩
    change ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), c * a x = 0
    rw [← Finset.mul_sum, ha.2, mul_zero]

@[simp, grind =]
theorem mem_subspaceH2 {w v : ℕ} {h : Fin w → ℝ} :
    h ∈ subspaceH2 w v ↔
      (∀ x : Fin w, x.1 < v → h x = 0) ∧
        ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h x = 0 :=
  Iff.rfl

/-- The spanning vector of $\mathcal{H}_3$, taking value $w - v$ on sensitive indices $x < v$ and
$-v$ on non-sensitive indices $x \ge v$. -/
def vecH3 (w v : ℕ) (x : Fin w) : ℝ :=
  if x.1 < v then ((w - v : ℕ) : ℝ) else -(v : ℝ)

theorem vecH3_def (w v : ℕ) (x : Fin w) :
    vecH3 w v x = if x.1 < v then ((w - v : ℕ) : ℝ) else -(v : ℝ) :=
  rfl

@[simp, grind =]
theorem vecH3_of_lt {w v : ℕ} {x : Fin w} (hx : x.1 < v) :
    vecH3 w v x = ((w - v : ℕ) : ℝ) := by simp [vecH3, hx]

@[simp, grind =]
theorem vecH3_of_le {w v : ℕ} {x : Fin w} (hx : v ≤ x.1) :
    vecH3 w v x = -(v : ℝ) := by simp [vecH3, Nat.not_lt.mpr hx]

/-- The one-dimensional inter-group contrast subspace $\mathcal{H}_3$ spanned by `vecH3 w v`. -/
def subspaceH3 (w v : ℕ) : Submodule ℝ (Fin w → ℝ) :=
  Submodule.span ℝ {vecH3 w v}

theorem mem_subspaceH3_iff {w v : ℕ} {h : Fin w → ℝ} :
    h ∈ subspaceH3 w v ↔ ∃ c : ℝ, c • vecH3 w v = h :=
  Submodule.mem_span_singleton

theorem vecH3_mem_subspaceH3 (w v : ℕ) : vecH3 w v ∈ subspaceH3 w v :=
  Submodule.subset_span (Set.mem_singleton _)

/-- Every vector in $\mathcal{H}_1$ lies in the direction space $\vec{\Delta}_w$. -/
theorem subspaceH1_le_directionSubspace (w v : ℕ) :
    subspaceH1 w v ≤ directionSubspace w := by
  intro h hh
  rw [mem_directionSubspace, ← sum_filter_lt_add_filter_le v h, hh.2, zero_add]
  exact Finset.sum_eq_zero fun x hx ↦ hh.1 x (by simpa using hx)

/-- Every vector in $\mathcal{H}_2$ lies in the direction space $\vec{\Delta}_w$. -/
theorem subspaceH2_le_directionSubspace (w v : ℕ) :
    subspaceH2 w v ≤ directionSubspace w := by
  intro h hh
  rw [mem_directionSubspace, ← sum_filter_lt_add_filter_le v h, hh.2, add_zero]
  exact Finset.sum_eq_zero fun x hx ↦ hh.1 x (by simpa using hx)

/-- For $v \le w$, the spanning vector `vecH3 w v` of $\mathcal{H}_3$ has zero total sum and thus
lies in $\vec{\Delta}_w$. -/
theorem vecH3_mem_directionSubspace {w v : ℕ} (hvw : v ≤ w) :
    vecH3 w v ∈ directionSubspace w := by
  rw [mem_directionSubspace, ← sum_filter_lt_add_filter_le v (vecH3 w v)]
  have h1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), vecH3 w v x =
        (v : ℝ) * ((w - v : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun x hx ↦ vecH3_of_lt (by simpa using hx)),
      Finset.sum_const, card_filter_lt_eq hvw, nsmul_eq_mul]
  have h2 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), vecH3 w v x =
        ((w - v : ℕ) : ℝ) * -(v : ℝ) := by
    rw [Finset.sum_congr rfl (fun x hx ↦ vecH3_of_le (by simpa using hx)),
      Finset.sum_const, card_filter_le_eq hvw, nsmul_eq_mul]
  rw [h1, h2]
  ring

/-- For $v \le w$, the subspace $\mathcal{H}_3$ is contained in $\vec{\Delta}_w$. -/
theorem subspaceH3_le_directionSubspace {w v : ℕ} (hvw : v ≤ w) :
    subspaceH3 w v ≤ directionSubspace w := by
  rw [subspaceH3, Submodule.span_singleton_le_iff_mem]
  exact vecH3_mem_directionSubspace hvw

/-! ### Pairwise Orthogonality and Norm of `vecH3` -/

/-- Any vector in $\mathcal{H}_1$ is orthogonal to any vector in $\mathcal{H}_2$ with respect to
the standard dot product. -/
theorem dotProduct_eq_zero_of_mem_subspaceH1_subspaceH2 {w v : ℕ} {h₁ h₂ : Fin w → ℝ}
    (h1 : h₁ ∈ subspaceH1 w v) (h2 : h₂ ∈ subspaceH2 w v) :
    dotProduct h₁ h₂ = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x.1 < v
  · rw [h2.1 x hx, mul_zero]
  · rw [h1.1 x (Nat.not_lt.mp hx), zero_mul]

/-- Any vector in $\mathcal{H}_1$ is orthogonal to `vecH3 w v`. -/
theorem dotProduct_vecH3_of_mem_subspaceH1 {w v : ℕ} {h₁ : Fin w → ℝ}
    (h1 : h₁ ∈ subspaceH1 w v) :
    dotProduct h₁ (vecH3 w v) = 0 := by
  change ∑ x : Fin w, h₁ x * vecH3 w v x = 0
  rw [← sum_filter_lt_add_filter_le v (fun x ↦ h₁ x * vecH3 w v x)]
  have hlt :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h₁ x * vecH3 w v x = 0 := by
    calc
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h₁ x * vecH3 w v x =
          (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h₁ x) *
            ((w - v : ℕ) : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [vecH3_of_lt (by simpa using hx)]
      _ = 0 := by rw [h1.2, zero_mul]
  have hge :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h₁ x * vecH3 w v x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [h1.1 x (by simpa using hx), zero_mul]
  rw [hlt, hge, add_zero]

/-- Any vector in $\mathcal{H}_1$ is orthogonal to any vector in $\mathcal{H}_3$. -/
theorem dotProduct_eq_zero_of_mem_subspaceH1_subspaceH3 {w v : ℕ} {h₁ h₃ : Fin w → ℝ}
    (h1 : h₁ ∈ subspaceH1 w v) (h3 : h₃ ∈ subspaceH3 w v) :
    dotProduct h₁ h₃ = 0 := by
  rcases mem_subspaceH3_iff.mp h3 with ⟨c, rfl⟩
  rw [dotProduct_smul, dotProduct_vecH3_of_mem_subspaceH1 h1, smul_eq_mul, mul_zero]

/-- Any vector in $\mathcal{H}_2$ is orthogonal to `vecH3 w v`. -/
theorem dotProduct_vecH3_of_mem_subspaceH2 {w v : ℕ} {h₂ : Fin w → ℝ}
    (h2 : h₂ ∈ subspaceH2 w v) :
    dotProduct h₂ (vecH3 w v) = 0 := by
  change ∑ x : Fin w, h₂ x * vecH3 w v x = 0
  rw [← sum_filter_lt_add_filter_le v (fun x ↦ h₂ x * vecH3 w v x)]
  have hlt :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h₂ x * vecH3 w v x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [h2.1 x (by simpa using hx), zero_mul]
  have hge :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h₂ x * vecH3 w v x = 0 := by
    calc
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h₂ x * vecH3 w v x =
          (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h₂ x) * -(v : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [vecH3_of_le (by simpa using hx)]
      _ = 0 := by rw [h2.2, zero_mul]
  rw [hlt, hge, add_zero]

/-- Any vector in $\mathcal{H}_2$ is orthogonal to any vector in $\mathcal{H}_3$. -/
theorem dotProduct_eq_zero_of_mem_subspaceH2_subspaceH3 {w v : ℕ} {h₂ h₃ : Fin w → ℝ}
    (h2 : h₂ ∈ subspaceH2 w v) (h3 : h₃ ∈ subspaceH3 w v) :
    dotProduct h₂ h₃ = 0 := by
  rcases mem_subspaceH3_iff.mp h3 with ⟨c, rfl⟩
  rw [dotProduct_smul, dotProduct_vecH3_of_mem_subspaceH2 h2, smul_eq_mul, mul_zero]

/-- The squared Euclidean norm of `vecH3 w v` equals $v w (w - v)$ for $v \le w$. -/
theorem dotProduct_vecH3_self {w v : ℕ} (hvw : v ≤ w) :
    dotProduct (vecH3 w v) (vecH3 w v) = (v : ℝ) * (w : ℝ) * ((w - v : ℕ) : ℝ) := by
  change ∑ x : Fin w, vecH3 w v x * vecH3 w v x = (v : ℝ) * (w : ℝ) * ((w - v : ℕ) : ℝ)
  rw [← sum_filter_lt_add_filter_le v (fun x ↦ vecH3 w v x * vecH3 w v x)]
  have h1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), vecH3 w v x * vecH3 w v x =
        (v : ℝ) * (((w - v : ℕ) : ℝ) * ((w - v : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [vecH3_of_lt (by simpa using hx)]),
      Finset.sum_const, card_filter_lt_eq hvw, nsmul_eq_mul]
  have h2 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), vecH3 w v x * vecH3 w v x =
        ((w - v : ℕ) : ℝ) * (-(v : ℝ) * -(v : ℝ)) := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [vecH3_of_le (by simpa using hx)]),
      Finset.sum_const, card_filter_le_eq hvw, nsmul_eq_mul]
  have hcast : ((w - v : ℕ) : ℝ) + (v : ℝ) = (w : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hvw
  rw [h1, h2, ← hcast]
  ring

theorem dotProduct_vecH3_self_pos {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) :
    0 < dotProduct (vecH3 w v) (vecH3 w v) := by
  rw [dotProduct_vecH3_self hvw.le]
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < ((w - v : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem vecH3_ne_zero {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) :
    vecH3 w v ≠ 0 := by
  intro h0
  have hpos := dotProduct_vecH3_self_pos hv hvw
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Explicit Orthogonal Projections $\Pi_1, \Pi_2, \Pi_3$ -/

/-- The orthogonal projection $\Pi_1 : \mathbb{R}^w \to \mathbb{R}^w$ onto $\mathcal{H}_1$. -/
noncomputable def projH1 (w v : ℕ) (z : Fin w → ℝ) (x : Fin w) : ℝ :=
  if x.1 < v then
    z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ)
  else 0

/-- The orthogonal projection $\Pi_2 : \mathbb{R}^w \to \mathbb{R}^w$ onto $\mathcal{H}_2$. -/
noncomputable def projH2 (w v : ℕ) (z : Fin w → ℝ) (x : Fin w) : ℝ :=
  if v ≤ x.1 then
    z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') / ((w : ℝ) - (v : ℝ))
  else 0

/-- The orthogonal projection $\Pi_3 : \mathbb{R}^w \to \mathbb{R}^w$ onto $\mathcal{H}_3$. -/
noncomputable def projH3 (w v : ℕ) (z : Fin w → ℝ) (x : Fin w) : ℝ :=
  ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ) -
    (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') / ((w : ℝ) - (v : ℝ))) *
    (if x.1 < v then ((w : ℝ) - (v : ℝ)) / (w : ℝ) else -(v : ℝ) / (w : ℝ))

theorem projH1_def (w v : ℕ) (z : Fin w → ℝ) (x : Fin w) :
    projH1 w v z x =
      if x.1 < v then
        z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ)
      else 0 :=
  rfl

theorem projH2_def (w v : ℕ) (z : Fin w → ℝ) (x : Fin w) :
    projH2 w v z x =
      if v ≤ x.1 then
        z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') / ((w : ℝ) - (v : ℝ))
      else 0 :=
  rfl

theorem projH3_def (w v : ℕ) (z : Fin w → ℝ) (x : Fin w) :
    projH3 w v z x =
      ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ) -
        (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') / ((w : ℝ) - (v : ℝ))) *
        (if x.1 < v then ((w : ℝ) - (v : ℝ)) / (w : ℝ) else -(v : ℝ) / (w : ℝ)) :=
  rfl

@[simp, grind =]
theorem projH1_of_lt {w v : ℕ} (z : Fin w → ℝ) {x : Fin w} (hx : x.1 < v) :
    projH1 w v z x =
      z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ) := by
  simp [projH1, hx]

@[simp, grind =]
theorem projH1_of_le {w v : ℕ} (z : Fin w → ℝ) {x : Fin w} (hx : v ≤ x.1) :
    projH1 w v z x = 0 := by simp [projH1, Nat.not_lt.mpr hx]

@[simp, grind =]
theorem projH2_of_lt {w v : ℕ} (z : Fin w → ℝ) {x : Fin w} (hx : x.1 < v) :
    projH2 w v z x = 0 := by simp [projH2, Nat.not_le.mpr hx]

@[simp, grind =]
theorem projH2_of_le {w v : ℕ} (z : Fin w → ℝ) {x : Fin w} (hx : v ≤ x.1) :
    projH2 w v z x =
      z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') / ((w : ℝ) - (v : ℝ)) := by
  simp [projH2, hx]

/-- Expression of $\Pi_3(z)$ as a scalar multiple of `vecH3 w v`. -/
theorem projH3_eq_smul_vecH3 {w v : ℕ} (hvw : v ≤ w) (z : Fin w → ℝ) :
    projH3 w v z =
      ((((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ) -
        (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') / ((w : ℝ) - (v : ℝ))) /
        (w : ℝ))) • vecH3 w v := by
  ext x
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw
  by_cases hx : x.1 < v <;>
    simp [projH3, vecH3, hx, hcast, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Expression of $\Pi_3(z)$ as the orthogonal projection
$\frac{\langle z, u^{(3)} \rangle}{\|u^{(3)}\|_2^2} u^{(3)}$ onto $\mathcal{H}_3$. -/
theorem projH3_eq_dotProduct_div_smul_vecH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    (z : Fin w → ℝ) :
    projH3 w v z =
      (dotProduct z (vecH3 w v) / dotProduct (vecH3 w v) (vecH3 w v)) • vecH3 w v := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  have hdot :
      dotProduct z (vecH3 w v) =
        ((w : ℝ) - (v : ℝ)) * (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') -
          (v : ℝ) * (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') := by
    change ∑ x : Fin w, z x * vecH3 w v x = _
    rw [← sum_filter_lt_add_filter_le v (fun x ↦ z x * vecH3 w v x)]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x * vecH3 w v x =
          ((w : ℝ) - (v : ℝ)) * (∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x) := by
      rw [Finset.sum_congr rfl (fun x hx ↦ by
        rw [vecH3_of_lt (by simpa using hx), hcast]), ← Finset.sum_mul, mul_comm]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x * vecH3 w v x =
          -(v : ℝ) * (∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x) := by
      rw [Finset.sum_congr rfl (fun x hx ↦ by
        rw [vecH3_of_le (by simpa using hx)]), ← Finset.sum_mul, mul_comm]
    rw [h1, h2]
    ring
  rw [projH3_eq_smul_vecH3 hvw.le, hdot, dotProduct_vecH3_self hvw.le, hcast]
  congr 1
  field_simp [hv_ne, hw_ne, hsub_ne]

@[simp, grind =]
theorem projH1_zero (w v : ℕ) : projH1 w v 0 = 0 := by ext x; simp [projH1]

@[simp, grind =]
theorem projH2_zero (w v : ℕ) : projH2 w v 0 = 0 := by ext x; simp [projH2]

@[simp, grind =]
theorem projH3_zero (w v : ℕ) : projH3 w v 0 = 0 := by ext x; simp [projH3]

theorem projH1_add (w v : ℕ) (z₁ z₂ : Fin w → ℝ) :
    projH1 w v (z₁ + z₂) = projH1 w v z₁ + projH1 w v z₂ := by
  ext x
  by_cases hx : x.1 < v
  · simp only [Pi.add_apply, projH1_of_lt _ hx, Finset.sum_add_distrib]; ring
  · simp [projH1, hx]

theorem projH2_add (w v : ℕ) (z₁ z₂ : Fin w → ℝ) :
    projH2 w v (z₁ + z₂) = projH2 w v z₁ + projH2 w v z₂ := by
  ext x
  by_cases hx : v ≤ x.1
  · simp only [Pi.add_apply, projH2_of_le _ hx, Finset.sum_add_distrib]; ring
  · simp [projH2, hx]

theorem projH3_add (w v : ℕ) (z₁ z₂ : Fin w → ℝ) :
    projH3 w v (z₁ + z₂) = projH3 w v z₁ + projH3 w v z₂ := by
  ext x; simp only [Pi.add_apply, projH3, Finset.sum_add_distrib]; ring

theorem projH1_smul (w v : ℕ) (c : ℝ) (z : Fin w → ℝ) :
    projH1 w v (c • z) = c • projH1 w v z := by
  ext x
  by_cases hx : x.1 < v
  · simp only [Pi.smul_apply, smul_eq_mul, projH1_of_lt _ hx, ← Finset.mul_sum]; ring
  · simp [projH1, hx]

theorem projH2_smul (w v : ℕ) (c : ℝ) (z : Fin w → ℝ) :
    projH2 w v (c • z) = c • projH2 w v z := by
  ext x
  by_cases hx : v ≤ x.1
  · simp only [Pi.smul_apply, smul_eq_mul, projH2_of_le _ hx, ← Finset.mul_sum]; ring
  · simp [projH2, hx]

theorem projH3_smul (w v : ℕ) (c : ℝ) (z : Fin w → ℝ) :
    projH3 w v (c • z) = c • projH3 w v z := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, projH3, ← Finset.mul_sum]; ring

theorem projH1_sub (w v : ℕ) (z₁ z₂ : Fin w → ℝ) :
    projH1 w v (z₁ - z₂) = projH1 w v z₁ - projH1 w v z₂ := by
  rw [sub_eq_add_neg, projH1_add, ← neg_one_smul ℝ z₂, projH1_smul, neg_one_smul, ← sub_eq_add_neg]

theorem projH2_sub (w v : ℕ) (z₁ z₂ : Fin w → ℝ) :
    projH2 w v (z₁ - z₂) = projH2 w v z₁ - projH2 w v z₂ := by
  rw [sub_eq_add_neg, projH2_add, ← neg_one_smul ℝ z₂, projH2_smul, neg_one_smul, ← sub_eq_add_neg]

theorem projH3_sub (w v : ℕ) (z₁ z₂ : Fin w → ℝ) :
    projH3 w v (z₁ - z₂) = projH3 w v z₁ - projH3 w v z₂ := by
  rw [sub_eq_add_neg, projH3_add, ← neg_one_smul ℝ z₂, projH3_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Linear map bundling of $\Pi_1$. -/
noncomputable def projH1LinearMap (w v : ℕ) : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ) :=
  ⟨⟨projH1 w v, projH1_add w v⟩, projH1_smul w v⟩

/-- Linear map bundling of $\Pi_2$. -/
noncomputable def projH2LinearMap (w v : ℕ) : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ) :=
  ⟨⟨projH2 w v, projH2_add w v⟩, projH2_smul w v⟩

/-- Linear map bundling of $\Pi_3$. -/
noncomputable def projH3LinearMap (w v : ℕ) : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ) :=
  ⟨⟨projH3 w v, projH3_add w v⟩, projH3_smul w v⟩

/-- For $1 \le v \le w$, the image of $\Pi_1$ lies in $\mathcal{H}_1$. -/
theorem projH1_mem_subspaceH1 {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (z : Fin w → ℝ) :
    projH1 w v z ∈ subspaceH1 w v := by
  rw [mem_subspaceH1]
  refine ⟨fun x hx ↦ projH1_of_le z hx, ?_⟩
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), projH1 w v z x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v),
          (z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ)) :=
      Finset.sum_congr rfl fun x hx ↦ projH1_of_lt z (by simpa using hx)
    _ = (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), z x) -
          (v : ℝ) * ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_lt_eq hvw, nsmul_eq_mul]
    _ = 0 := by rw [mul_div_cancel₀ _ hv_ne, sub_self]

/-- For $v < w$, the image of $\Pi_2$ lies in $\mathcal{H}_2$. -/
theorem projH2_mem_subspaceH2 {w v : ℕ} (hvw : v < w) (z : Fin w → ℝ) :
    projH2 w v z ∈ subspaceH2 w v := by
  rw [mem_subspaceH2]
  refine ⟨fun x hx ↦ projH2_of_lt z hx, ?_⟩
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), projH2 w v z x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1),
          (z x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') /
            ((w : ℝ) - (v : ℝ))) :=
      Finset.sum_congr rfl fun x hx ↦ projH2_of_le z (by simpa using hx)
    _ = (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), z x) -
          ((w : ℝ) - (v : ℝ)) *
            ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') /
              ((w : ℝ) - (v : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_le_eq hvw.le, nsmul_eq_mul, hcast]
    _ = 0 := by rw [mul_div_cancel₀ _ hsub_ne, sub_self]

/-- For $v \le w$, the image of $\Pi_3$ lies in $\mathcal{H}_3$. -/
theorem projH3_mem_subspaceH3 {w v : ℕ} (hvw : v ≤ w) (z : Fin w → ℝ) :
    projH3 w v z ∈ subspaceH3 w v :=
  mem_subspaceH3_iff.mpr ⟨_, (projH3_eq_smul_vecH3 hvw z).symm⟩

/-- $\Pi_1$ acts as the identity on $\mathcal{H}_1$. -/
theorem projH1_eq_self_of_mem {w v : ℕ} {h : Fin w → ℝ} (hh : h ∈ subspaceH1 w v) :
    projH1 w v h = h := by
  ext x
  by_cases hx : x.1 < v
  · rw [projH1_of_lt h hx, hh.2, zero_div, sub_zero]
  · rw [projH1_of_le h (Nat.not_lt.mp hx), hh.1 x (Nat.not_lt.mp hx)]

/-- $\Pi_2$ acts as the identity on $\mathcal{H}_2$. -/
theorem projH2_eq_self_of_mem {w v : ℕ} {h : Fin w → ℝ} (hh : h ∈ subspaceH2 w v) :
    projH2 w v h = h := by
  ext x
  by_cases hx : v ≤ x.1
  · rw [projH2_of_le h hx, hh.2, zero_div, sub_zero]
  · rw [projH2_of_lt h (Nat.not_le.mp hx), hh.1 x (Nat.not_le.mp hx)]

/-- $\Pi_3$ acts as the identity on $\mathcal{H}_3$ for $1 \le v < w$. -/
theorem projH3_eq_self_of_mem {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {h : Fin w → ℝ}
    (hh : h ∈ subspaceH3 w v) :
    projH3 w v h = h := by
  rcases mem_subspaceH3_iff.mp hh with ⟨c, rfl⟩
  rw [projH3_smul, projH3_eq_dotProduct_div_smul_vecH3 hv hvw (vecH3 w v),
    div_self (ne_of_gt (dotProduct_vecH3_self_pos hv hvw)), one_smul]

/-- Idempotence of $\Pi_1$: $\Pi_1(\Pi_1(z)) = \Pi_1(z)$ for $1 \le v \le w$. -/
@[simp, grind =]
theorem projH1_idem {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (z : Fin w → ℝ) :
    projH1 w v (projH1 w v z) = projH1 w v z :=
  projH1_eq_self_of_mem (projH1_mem_subspaceH1 hv hvw z)

/-- Idempotence of $\Pi_2$: $\Pi_2(\Pi_2(z)) = \Pi_2(z)$ for $v < w$. -/
@[simp, grind =]
theorem projH2_idem {w v : ℕ} (hvw : v < w) (z : Fin w → ℝ) :
    projH2 w v (projH2 w v z) = projH2 w v z :=
  projH2_eq_self_of_mem (projH2_mem_subspaceH2 hvw z)

/-- Idempotence of $\Pi_3$: $\Pi_3(\Pi_3(z)) = \Pi_3(z)$ for $1 \le v < w$. -/
@[simp, grind =]
theorem projH3_idem {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (z : Fin w → ℝ) :
    projH3 w v (projH3 w v z) = projH3 w v z :=
  projH3_eq_self_of_mem hv hvw (projH3_mem_subspaceH3 hvw.le z)

/-- $\Pi_1$ annihilates constant vectors for $1 \le v \le w$. -/
@[simp]
theorem projH1_const {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (c : ℝ) :
    projH1 w v (fun _ ↦ c) = 0 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  by_cases hx : x.1 < v
  · rw [projH1_of_lt _ hx, Finset.sum_const, card_filter_lt_eq hvw, nsmul_eq_mul,
      mul_div_cancel_left₀ c hv_ne, sub_self, Pi.zero_apply]
  · simp [projH1, hx]

/-- $\Pi_2$ annihilates constant vectors for $v < w$. -/
@[simp]
theorem projH2_const {w v : ℕ} (hvw : v < w) (c : ℝ) :
    projH2 w v (fun _ ↦ c) = 0 := by
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  ext x
  by_cases hx : v ≤ x.1
  · rw [projH2_of_le _ hx, Finset.sum_const, card_filter_le_eq hvw.le, nsmul_eq_mul, hcast,
      mul_div_cancel_left₀ c hsub_ne, sub_self, Pi.zero_apply]
  · simp [projH2, hx]

/-- $\Pi_3$ annihilates constant vectors for $1 \le v < w$. -/
@[simp]
theorem projH3_const {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (c : ℝ) :
    projH3 w v (fun _ ↦ c) = 0 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  ext x
  simp only [projH3, Finset.sum_const, card_filter_lt_eq hvw.le, card_filter_le_eq hvw.le,
    nsmul_eq_mul, hcast, mul_div_cancel_left₀ c hv_ne, mul_div_cancel_left₀ c hsub_ne, sub_self,
    zero_mul, Pi.zero_apply]

/-- $\Pi_1$ annihilates $\mathcal{H}_2$. -/
theorem projH1_eq_zero_of_mem_subspaceH2 {w v : ℕ} {h : Fin w → ℝ} (hh : h ∈ subspaceH2 w v) :
    projH1 w v h = 0 := by
  ext x
  by_cases hx : x.1 < v
  · have hsum : ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), h x' = 0 :=
      Finset.sum_eq_zero fun x' hx' ↦ hh.1 x' (by simpa using hx')
    rw [projH1_of_lt h hx, hh.1 x hx, hsum, zero_div, sub_self, Pi.zero_apply]
  · simp [projH1, hx]

/-- $\Pi_1$ annihilates $\mathcal{H}_3$ for $1 \le v \le w$. -/
theorem projH1_eq_zero_of_mem_subspaceH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) {h : Fin w → ℝ}
    (hh : h ∈ subspaceH3 w v) :
    projH1 w v h = 0 := by
  rcases mem_subspaceH3_iff.mp hh with ⟨c, rfl⟩
  rw [projH1_smul]
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvec : projH1 w v (vecH3 w v) = 0 := by
    ext x
    by_cases hx : x.1 < v
    · have hsum :
          ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), vecH3 w v x' =
            (v : ℝ) * ((w - v : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl (fun x' hx' ↦ vecH3_of_lt (by simpa using hx')),
          Finset.sum_const, card_filter_lt_eq hvw, nsmul_eq_mul]
      rw [projH1_of_lt _ hx, vecH3_of_lt hx, hsum, mul_div_cancel_left₀ _ hv_ne, sub_self,
        Pi.zero_apply]
    · simp [projH1, hx]
  rw [hvec, smul_zero]

/-- $\Pi_2$ annihilates $\mathcal{H}_1$. -/
theorem projH2_eq_zero_of_mem_subspaceH1 {w v : ℕ} {h : Fin w → ℝ} (hh : h ∈ subspaceH1 w v) :
    projH2 w v h = 0 := by
  ext x
  by_cases hx : v ≤ x.1
  · have hsum : ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), h x' = 0 :=
      Finset.sum_eq_zero fun x' hx' ↦ hh.1 x' (by simpa using hx')
    rw [projH2_of_le h hx, hh.1 x hx, hsum, zero_div, sub_self, Pi.zero_apply]
  · simp [projH2, hx]

/-- $\Pi_2$ annihilates $\mathcal{H}_3$ for $v < w$. -/
theorem projH2_eq_zero_of_mem_subspaceH3 {w v : ℕ} (hvw : v < w) {h : Fin w → ℝ}
    (hh : h ∈ subspaceH3 w v) :
    projH2 w v h = 0 := by
  rcases mem_subspaceH3_iff.mp hh with ⟨c, rfl⟩
  rw [projH2_smul]
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  have hvec : projH2 w v (vecH3 w v) = 0 := by
    ext x
    by_cases hx : v ≤ x.1
    · have hsum :
          ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), vecH3 w v x' =
            ((w : ℝ) - (v : ℝ)) * -(v : ℝ) := by
        rw [Finset.sum_congr rfl (fun x' hx' ↦ vecH3_of_le (by simpa using hx')),
          Finset.sum_const, card_filter_le_eq hvw.le, nsmul_eq_mul, hcast]
      rw [projH2_of_le _ hx, vecH3_of_le hx, hsum, mul_div_cancel_left₀ _ hsub_ne, sub_self,
        Pi.zero_apply]
    · simp [projH2, hx]
  rw [hvec, smul_zero]

/-- $\Pi_3$ annihilates $\mathcal{H}_1$. -/
theorem projH3_eq_zero_of_mem_subspaceH1 {w v : ℕ} {h : Fin w → ℝ} (hh : h ∈ subspaceH1 w v) :
    projH3 w v h = 0 := by
  ext x
  have hsum2 : ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), h x' = 0 :=
    Finset.sum_eq_zero fun x' hx' ↦ hh.1 x' (by simpa using hx')
  simp [projH3, hh.2, hsum2]

/-- $\Pi_3$ annihilates $\mathcal{H}_2$. -/
theorem projH3_eq_zero_of_mem_subspaceH2 {w v : ℕ} {h : Fin w → ℝ} (hh : h ∈ subspaceH2 w v) :
    projH3 w v h = 0 := by
  ext x
  have hsum1 : ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), h x' = 0 :=
    Finset.sum_eq_zero fun x' hx' ↦ hh.1 x' (by simpa using hx')
  simp [projH3, hh.2, hsum1]

/-! ### Orthogonal Decomposition and Self-Adjointness -/

/-- For $1 \le v < w$ and any $z \in \mathbb{R}^w$, the sum of the three projections satisfies
$\Pi_1(z) + \Pi_2(z) + \Pi_3(z) = z - (\frac{1}{w}\sum_x z_x)\mathbf{1}_w$. -/
theorem projH1_add_projH2_add_projH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    (z : Fin w → ℝ) (x : Fin w) :
    projH1 w v z x + projH2 w v z x + projH3 w v z x =
      z x - (∑ x' : Fin w, z x') / (w : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  rw [← sum_filter_lt_add_filter_le v z]
  by_cases hx : x.1 < v
  · have hnot : ¬ v ≤ x.1 := Nat.not_le.mpr hx
    simp only [projH1, projH2, projH3, hx, hnot, ↓reduceIte]
    field_simp [hv_ne, hw_ne, hsub_ne]
    ring
  · have hle : v ≤ x.1 := Nat.not_lt.mp hx
    simp only [projH1, projH2, projH3, hx, hle, ↓reduceIte]
    field_simp [hv_ne, hw_ne, hsub_ne]
    ring

/-- Every vector $h \in \vec{\Delta}_w$ decomposes as $h = \Pi_1(h) + \Pi_2(h) + \Pi_3(h)$ for
$1 \le v < w$. -/
theorem eq_projH1_add_projH2_add_projH3_of_mem_directionSubspace {w v : ℕ} (hv : 1 ≤ v)
    (hvw : v < w) {h : Fin w → ℝ} (hh : h ∈ directionSubspace w) :
    h = projH1 w v h + projH2 w v h + projH3 w v h := by
  ext x
  simp only [Pi.add_apply, projH1_add_projH2_add_projH3 hv hvw h x,
    mem_directionSubspace.mp hh, zero_div, sub_zero]

/-- For $1 \le v < w$, the direction space $\vec{\Delta}_w$ is the supremum of the three mutually
orthogonal subspaces $\mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3$. -/
theorem directionSubspace_eq_sup {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) :
    directionSubspace w = subspaceH1 w v ⊔ subspaceH2 w v ⊔ subspaceH3 w v := by
  refine le_antisymm ?_ ?_
  · intro h hh
    rw [eq_projH1_add_projH2_add_projH3_of_mem_directionSubspace hv hvw hh]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left (projH1_mem_subspaceH1 hv hvw.le h)))
        (Submodule.mem_sup_left (Submodule.mem_sup_right (projH2_mem_subspaceH2 hvw h))))
      (Submodule.mem_sup_right (projH3_mem_subspaceH3 hvw.le h))
  · exact sup_le
      (sup_le (subspaceH1_le_directionSubspace w v) (subspaceH2_le_directionSubspace w v))
      (subspaceH3_le_directionSubspace hvw.le)

/-- For $1 \le v < w$, $z - \Pi_1(z)$ is orthogonal to every $h \in \mathcal{H}_1$. -/
theorem dotProduct_projH1_eq_of_mem_subspaceH1 {w v : ℕ} {z h : Fin w → ℝ}
    (hh : h ∈ subspaceH1 w v) :
    dotProduct (projH1 w v z) h = dotProduct z h := by
  change ∑ x : Fin w, projH1 w v z x * h x = ∑ x : Fin w, z x * h x
  rw [← sum_filter_lt_add_filter_le v (fun x ↦ projH1 w v z x * h x),
    ← sum_filter_lt_add_filter_le v (fun x ↦ z x * h x)]
  have hge1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), projH1 w v z x * h x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hh.1 x (by simpa using hx), mul_zero]
  have hge2 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), z x * h x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hh.1 x (by simpa using hx), mul_zero]
  rw [hge1, hge2, add_zero, add_zero]
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), projH1 w v z x * h x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v),
          (z x * h x -
            ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ)) * h x) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [projH1_of_lt z (by simpa using hx), sub_mul]
    _ = (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), z x * h x) -
          ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), z x') / (v : ℝ)) *
            (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), h x) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), z x * h x := by
      rw [hh.2, mul_zero, sub_zero]

/-- For $v < w$, $z - \Pi_2(z)$ is orthogonal to every $h \in \mathcal{H}_2$. -/
theorem dotProduct_projH2_eq_of_mem_subspaceH2 {w v : ℕ} {z h : Fin w → ℝ}
    (hh : h ∈ subspaceH2 w v) :
    dotProduct (projH2 w v z) h = dotProduct z h := by
  change ∑ x : Fin w, projH2 w v z x * h x = ∑ x : Fin w, z x * h x
  rw [← sum_filter_lt_add_filter_le v (fun x ↦ projH2 w v z x * h x),
    ← sum_filter_lt_add_filter_le v (fun x ↦ z x * h x)]
  have hlt1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), projH2 w v z x * h x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hh.1 x (by simpa using hx), mul_zero]
  have hlt2 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ x.1 < v), z x * h x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hh.1 x (by simpa using hx), mul_zero]
  rw [hlt1, hlt2, zero_add, zero_add]
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), projH2 w v z x * h x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1),
          (z x * h x -
            ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') /
              ((w : ℝ) - (v : ℝ))) * h x) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [projH2_of_le z (by simpa using hx), sub_mul]
    _ = (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), z x * h x) -
          ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), z x') /
            ((w : ℝ) - (v : ℝ))) *
            (∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), h x) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ x ∈ Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1), z x * h x := by
      rw [hh.2, mul_zero, sub_zero]

/-- For $1 \le v < w$, $z - \Pi_3(z)$ is orthogonal to every $h \in \mathcal{H}_3$. -/
theorem dotProduct_projH3_eq_of_mem_subspaceH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {z h : Fin w → ℝ} (hh : h ∈ subspaceH3 w v) :
    dotProduct (projH3 w v z) h = dotProduct z h := by
  rcases mem_subspaceH3_iff.mp hh with ⟨c, rfl⟩
  have hpos := ne_of_gt (dotProduct_vecH3_self_pos hv hvw)
  rw [projH3_eq_dotProduct_div_smul_vecH3 hv hvw z, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [hpos]

/-- Self-adjointness of $\Pi_1$ with respect to `dotProduct` for $1 \le v \le w$. -/
theorem dotProduct_projH1 {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (z₁ z₂ : Fin w → ℝ) :
    dotProduct (projH1 w v z₁) z₂ = dotProduct z₁ (projH1 w v z₂) := by
  calc
    dotProduct (projH1 w v z₁) z₂ = dotProduct z₂ (projH1 w v z₁) := dotProduct_comm _ _
    _ = dotProduct (projH1 w v z₂) (projH1 w v z₁) :=
      (dotProduct_projH1_eq_of_mem_subspaceH1 (projH1_mem_subspaceH1 hv hvw z₁)).symm
    _ = dotProduct (projH1 w v z₁) (projH1 w v z₂) := dotProduct_comm _ _
    _ = dotProduct z₁ (projH1 w v z₂) :=
      dotProduct_projH1_eq_of_mem_subspaceH1 (projH1_mem_subspaceH1 hv hvw z₂)

/-- Self-adjointness of $\Pi_2$ with respect to `dotProduct` for $v < w$. -/
theorem dotProduct_projH2 {w v : ℕ} (hvw : v < w) (z₁ z₂ : Fin w → ℝ) :
    dotProduct (projH2 w v z₁) z₂ = dotProduct z₁ (projH2 w v z₂) := by
  calc
    dotProduct (projH2 w v z₁) z₂ = dotProduct z₂ (projH2 w v z₁) := dotProduct_comm _ _
    _ = dotProduct (projH2 w v z₂) (projH2 w v z₁) :=
      (dotProduct_projH2_eq_of_mem_subspaceH2 (projH2_mem_subspaceH2 hvw z₁)).symm
    _ = dotProduct (projH2 w v z₁) (projH2 w v z₂) := dotProduct_comm _ _
    _ = dotProduct z₁ (projH2 w v z₂) :=
      dotProduct_projH2_eq_of_mem_subspaceH2 (projH2_mem_subspaceH2 hvw z₂)

/-- Self-adjointness of $\Pi_3$ with respect to `dotProduct` for $1 \le v < w$. -/
theorem dotProduct_projH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (z₁ z₂ : Fin w → ℝ) :
    dotProduct (projH3 w v z₁) z₂ = dotProduct z₁ (projH3 w v z₂) := by
  calc
    dotProduct (projH3 w v z₁) z₂ = dotProduct z₂ (projH3 w v z₁) := dotProduct_comm _ _
    _ = dotProduct (projH3 w v z₂) (projH3 w v z₁) :=
      (dotProduct_projH3_eq_of_mem_subspaceH3 hv hvw (projH3_mem_subspaceH3 hvw.le z₁)).symm
    _ = dotProduct (projH3 w v z₁) (projH3 w v z₂) := dotProduct_comm _ _
    _ = dotProduct z₁ (projH3 w v z₂) :=
      dotProduct_projH3_eq_of_mem_subspaceH3 hv hvw (projH3_mem_subspaceH3 hvw.le z₂)

/-- Pythagorean identity for the orthogonal projections $\Pi_1(z), \Pi_2(z), \Pi_3(z)$. -/
theorem pythagorean_projH1_projH2_projH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    (z : Fin w → ℝ) :
    ∑ x : Fin w, (projH1 w v z x + projH2 w v z x + projH3 w v z x) ^ 2 =
      (∑ x : Fin w, (projH1 w v z x) ^ 2) +
        (∑ x : Fin w, (projH2 w v z x) ^ 2) +
        (∑ x : Fin w, (projH3 w v z x) ^ 2) := by
  have h12 : dotProduct (projH1 w v z) (projH2 w v z) = 0 :=
    dotProduct_eq_zero_of_mem_subspaceH1_subspaceH2
      (projH1_mem_subspaceH1 hv hvw.le z) (projH2_mem_subspaceH2 hvw z)
  have h13 : dotProduct (projH1 w v z) (projH3 w v z) = 0 :=
    dotProduct_eq_zero_of_mem_subspaceH1_subspaceH3
      (projH1_mem_subspaceH1 hv hvw.le z) (projH3_mem_subspaceH3 hvw.le z)
  have h23 : dotProduct (projH2 w v z) (projH3 w v z) = 0 :=
    dotProduct_eq_zero_of_mem_subspaceH2_subspaceH3
      (projH2_mem_subspaceH2 hvw z) (projH3_mem_subspaceH3 hvw.le z)
  unfold dotProduct at h12 h13 h23
  have hpoint :
      ∑ x : Fin w, (projH1 w v z x + projH2 w v z x + projH3 w v z x) ^ 2 =
        ∑ x : Fin w,
          ((projH1 w v z x) ^ 2 + (projH2 w v z x) ^ 2 + (projH3 w v z x) ^ 2 +
            2 * (projH1 w v z x * projH2 w v z x) +
            2 * (projH1 w v z x * projH3 w v z x) +
            2 * (projH2 w v z x * projH3 w v z x)) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h12, h13, h23]
  ring

/-- For any direction vector $h \in \vec{\Delta}_w$, its squared $\ell_2$ norm decomposes into the
sum of the squared $\ell_2$ norms of its three projections $\Pi_1(h), \Pi_2(h), \Pi_3(h)$. -/
theorem sum_sq_eq_sum_sq_proj_of_mem_directionSubspace {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {h : Fin w → ℝ} (hh : h ∈ directionSubspace w) :
    ∑ x : Fin w, (h x) ^ 2 =
      (∑ x : Fin w, (projH1 w v h x) ^ 2) +
        (∑ x : Fin w, (projH2 w v h x) ^ 2) +
        (∑ x : Fin w, (projH3 w v h x) ^ 2) := by
  have heq := eq_projH1_add_projH2_add_projH3_of_mem_directionSubspace hv hvw hh
  conv_lhs => rw [heq]
  exact pythagorean_projH1_projH2_projH3 hv hvw h

/-! ### Simplex Projections and Two-Block Mixture Distribution $P^{(\alpha)}$ -/

/-- For any distribution $P \in \Delta_w$ and $1 \le v < w$,
$\Pi_3(P) = \frac{w \sum_{x < v} P_x - v}{v w (w - v)} \mathrm{vecH3}(w, v)$. -/
theorem projH3_of_mem_stdSimplex {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    projH3 w v P =
      (((w : ℝ) * (∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), P x) - (v : ℝ)) /
        ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ)))) • vecH3 w v := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hsum :
      ∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), P x =
        1 - ∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), P x := by
    have htot := sum_filter_lt_add_filter_le v P
    rw [hP.sum_eq_one] at htot
    linarith
  rw [projH3_eq_smul_vecH3 hvw.le P, hsum]
  congr 1
  field_simp [hv_ne, hw_ne, hsub_ne]
  ring

private theorem sum_filter_lt_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (α : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), distPAlpha w v α x = α := by
  simpa [sensitiveMass_def, sensitiveSet_def] using sensitiveMass_distPAlpha hv hvw α

private theorem sum_filter_le_distPAlpha {w v : ℕ} (hvw : v < w) (α : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), distPAlpha w v α x = 1 - α := by
  simpa [nonSensitiveMass_def, nonSensitiveSet_def] using nonSensitiveMass_distPAlpha hvw α

/-- Explicit coordinate formula for $\Pi_1(P - P^{(\alpha)})$ when $1 \le v \le w$. -/
theorem projH1_sub_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (P : Fin w → ℝ)
    (α : ℝ) (x : Fin w) :
    projH1 w v (P - distPAlpha w v α) x =
      if x.1 < v then
        P x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), P x') / (v : ℝ)
      else 0 := by
  rw [projH1_sub]
  have h0 : projH1 w v (distPAlpha w v α) x = 0 := by
    by_cases hx : x.1 < v
    · rw [projH1_of_lt _ hx, sum_filter_lt_distPAlpha hv hvw α, distPAlpha_of_lt α hx, sub_self]
    · simp [projH1, hx]
  simp [Pi.sub_apply, h0, projH1_def]

/-- Explicit coordinate formula for $\Pi_2(P - P^{(\alpha)})$ when $v < w$. -/
theorem projH2_sub_distPAlpha {w v : ℕ} (hvw : v < w) (P : Fin w → ℝ)
    (α : ℝ) (x : Fin w) :
    projH2 w v (P - distPAlpha w v α) x =
      if v ≤ x.1 then
        P x - (∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), P x') / ((w : ℝ) - (v : ℝ))
      else 0 := by
  rw [projH2_sub]
  have h0 : projH2 w v (distPAlpha w v α) x = 0 := by
    by_cases hx : v ≤ x.1
    · rw [projH2_of_le _ hx, sum_filter_le_distPAlpha hvw α, distPAlpha_of_le α hx, sub_self]
    · simp [projH2, hx]
  simp [Pi.sub_apply, h0, projH2_def]

/-- Explicit coordinate formula for $\Pi_3(P - P^{(\alpha)})$ when $P \in \Delta_w$ and
$1 \le v < w$. -/
theorem projH3_sub_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (α : ℝ) (x : Fin w) :
    projH3 w v (P - distPAlpha w v α) x =
      if x.1 < v then
        ((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), P x') - α) / (v : ℝ)
      else
        -(((∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), P x') - α) /
          ((w : ℝ) - (v : ℝ))) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (w : ℝ) - (v : ℝ) ≠ 0 := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    linarith
  have hsumP :
      ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ v ≤ i.1), P x' =
        1 - ∑ x' ∈ Finset.univ.filter (fun i : Fin w ↦ i.1 < v), P x' := by
    have htot := sum_filter_lt_add_filter_le v P
    rw [hP.sum_eq_one] at htot
    linarith
  simp only [projH3, Pi.sub_apply, Finset.sum_sub_distrib,
    sum_filter_lt_distPAlpha hv hvw.le α, sum_filter_le_distPAlpha hvw α, hsumP]
  by_cases hx : x.1 < v <;> · simp only [hx, ↓reduceIte]; field_simp [hv_ne, hw_ne, hsub_ne]; ring

/-! ### Dimensions and Orthonormal Basis Parseval Identities -/

private def sumLinearMap (w : ℕ) : (Fin w → ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∑ x : Fin w, h x
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [← Finset.mul_sum]

private theorem ker_sumLinearMap (w : ℕ) :
    LinearMap.ker (sumLinearMap w) = directionSubspace w :=
  rfl

/-- The dimension of the direction space $\vec{\Delta}_w$ is $w - 1$. -/
theorem finrank_directionSubspace (w : ℕ) :
    Module.finrank ℝ (directionSubspace w) = w - 1 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact Module.finrank_zero_of_subsingleton
  · have hrk := LinearMap.finrank_range_add_finrank_ker (sumLinearMap w)
    rw [ker_sumLinearMap, Module.finrank_pi, Fintype.card_fin] at hrk
    have hsurj : LinearMap.range (sumLinearMap w) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      let x₀ : Fin w := ⟨0, hw⟩
      refine ⟨Pi.single x₀ c, ?_⟩
      change ∑ x : Fin w, Pi.single x₀ c x = c
      simp [Pi.single_apply]
    rw [hsurj, finrank_top, CommSemiring.finrank_self] at hrk
    omega

/-- Linear equivalence between $\mathcal{H}_1(w, v)$ and $\vec{\Delta}_v$ for $v \le w$. -/
def subspaceH1EquivDirectionSubspace {w v : ℕ} (hvw : v ≤ w) :
    subspaceH1 w v ≃ₗ[ℝ] directionSubspace v where
  toFun h :=
    ⟨fun i : Fin v ↦ h.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw⟩, by
      rw [mem_directionSubspace, ← sum_filter_lt_eq_sum_fin hvw h.1]
      exact h.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun x : Fin w ↦ if hx : x.1 < v then g.1 ⟨x.1, hx⟩ else 0, by
      rw [mem_subspaceH1]
      refine ⟨fun x hx ↦ by
        have hnot : ¬ x.1 < v := Nat.not_lt.mpr hx
        simp [hnot], ?_⟩
      rw [sum_filter_lt_eq_sum_fin hvw]
      have hcongr :
          (∑ i : Fin v, (if hx : i.1 < v then g.1 ⟨i.1, hx⟩ else 0)) =
            ∑ i : Fin v, g.1 i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      exact hcongr.trans g.2⟩
  left_inv h := by
    apply Subtype.ext
    funext x
    dsimp
    split_ifs with hx
    · rfl
    · exact (h.2.1 x (Nat.not_lt.mp hx)).symm
  right_inv g := by
    apply Subtype.ext
    funext i
    dsimp
    simp [i.2]

/-- The dimension of $\mathcal{H}_1$ is $d_1 = v - 1$ for $v \le w$. -/
theorem finrank_subspaceH1 {w v : ℕ} (hvw : v ≤ w) :
    Module.finrank ℝ (subspaceH1 w v) = v - 1 := by
  rw [(subspaceH1EquivDirectionSubspace hvw).finrank_eq, finrank_directionSubspace]

/-- Linear equivalence between $\mathcal{H}_2(w, v)$ and $\vec{\Delta}_{w - v}$ for $v \le w$. -/
def subspaceH2EquivDirectionSubspace {w v : ℕ} (hvw : v ≤ w) :
    subspaceH2 w v ≃ₗ[ℝ] directionSubspace (w - v) where
  toFun h :=
    ⟨fun i : Fin (w - v) ↦ h.1 ⟨v + i.1, by omega⟩, by
      rw [mem_directionSubspace, ← sum_filter_le_eq_sum_fin hvw h.1]
      exact h.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun x : Fin w ↦ if hx : v ≤ x.1 then g.1 ⟨x.1 - v, by omega⟩ else 0, by
      rw [mem_subspaceH2]
      refine ⟨fun x hx ↦ by
        have hnot : ¬ v ≤ x.1 := Nat.not_le.mpr hx
        simp [hnot], ?_⟩
      rw [sum_filter_le_eq_sum_fin hvw]
      have hcongr :
          (∑ i : Fin (w - v),
            (if hx : v ≤ v + i.1 then g.1 ⟨v + i.1 - v, by omega⟩ else 0)) =
            ∑ i : Fin (w - v), g.1 i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle : v ≤ v + i.1 := Nat.le_add_right v i.1
        simp only [hle, ↓reduceDIte]
        exact congrArg g.1 (Fin.ext (Nat.add_sub_cancel_left v i.1))
      exact hcongr.trans g.2⟩
  left_inv h := by
    apply Subtype.ext
    funext x
    dsimp
    split_ifs with hx
    · exact congrArg h.1 (Fin.ext (Nat.add_sub_of_le hx))
    · exact (h.2.1 x (Nat.not_le.mp hx)).symm
  right_inv g := by
    apply Subtype.ext
    funext i
    dsimp
    have hle : v ≤ v + i.1 := Nat.le_add_right v i.1
    simp only [hle, ↓reduceDIte]
    exact congrArg g.1 (Fin.ext (Nat.add_sub_cancel_left v i.1))

/-- The dimension of $\mathcal{H}_2$ is $d_2 = w - v - 1$ for $v \le w$. -/
theorem finrank_subspaceH2 {w v : ℕ} (hvw : v ≤ w) :
    Module.finrank ℝ (subspaceH2 w v) = w - v - 1 := by
  rw [(subspaceH2EquivDirectionSubspace hvw).finrank_eq, finrank_directionSubspace]

/-- The dimension of $\mathcal{H}_3$ is $d_3 = 1$ for $1 \le v < w$. -/
theorem finrank_subspaceH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) :
    Module.finrank ℝ (subspaceH3 w v) = 1 :=
  finrank_span_singleton (vecH3_ne_zero hv hvw)

/-- Image of a submodule $U \le \mathbb{R}^w$ in `EuclideanSpace ℝ (Fin w)`. -/
abbrev toEuclideanSubmodule {w : ℕ} (U : Submodule ℝ (Fin w → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin w)) :=
  U.map (WithLp.linearEquiv 2 ℝ (Fin w → ℝ)).symm.toLinearMap

/-- Canonical orthonormal basis of `toEuclideanSubmodule U` when $\dim(U) = d$. -/
noncomputable def euclideanSubmoduleONB {w d : ℕ} (U : Submodule ℝ (Fin w → ℝ))
    (hd : Module.finrank ℝ U = d) :
    OrthonormalBasis (Fin d) ℝ (toEuclideanSubmodule U) :=
  (stdOrthonormalBasis ℝ (toEuclideanSubmodule U)).reindex
    (finCongr ((LinearEquiv.finrank_map_eq _ U).trans hd))

/-- An orthonormal basis of a submodule $U \le \mathbb{R}^w$ of dimension $d$. -/
noncomputable def subspaceONB {w d : ℕ} (U : Submodule ℝ (Fin w → ℝ))
    (hd : Module.finrank ℝ U = d) (j : Fin d) : Fin w → ℝ :=
  ((euclideanSubmoduleONB U hd j : toEuclideanSubmodule U) : EuclideanSpace ℝ (Fin w)).ofLp

theorem subspaceONB_mem {w d : ℕ} (U : Submodule ℝ (Fin w → ℝ))
    (hd : Module.finrank ℝ U = d) (j : Fin d) :
    subspaceONB U hd j ∈ U := by
  rcases (euclideanSubmoduleONB U hd j).2 with ⟨u, hu, heq⟩
  have hval : subspaceONB U hd j = u := by
    unfold subspaceONB
    rw [← heq]
    rfl
  exact hval ▸ hu

theorem dotProduct_subspaceONB {w d : ℕ} (U : Submodule ℝ (Fin w → ℝ))
    (hd : Module.finrank ℝ U = d) (j k : Fin d) :
    dotProduct (subspaceONB U hd j) (subspaceONB U hd k) = if j = k then 1 else 0 := by
  have hinner := (euclideanSubmoduleONB U hd).inner_eq_ite j k
  rw [← hinner, Submodule.coe_inner, PiLp.inner_apply]
  unfold dotProduct subspaceONB
  refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

theorem sum_sq_dotProduct_subspaceONB_of_mem {w d : ℕ} (U : Submodule ℝ (Fin w → ℝ))
    (hd : Module.finrank ℝ U = d) {u : Fin w → ℝ} (hu : u ∈ U) :
    ∑ j : Fin d, (dotProduct u (subspaceONB U hd j)) ^ 2 = ∑ x : Fin w, (u x) ^ 2 := by
  let uE : toEuclideanSubmodule U :=
    ⟨(WithLp.linearEquiv 2 ℝ (Fin w → ℝ)).symm u, ⟨u, hu, rfl⟩⟩
  have hparseval := (euclideanSubmoduleONB U hd).sum_sq_inner_left uE
  have hnorm : ‖uE‖ ^ 2 = ∑ x : Fin w, (u x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun x _ ↦ (sq (u x)).symm
  rw [← hnorm, ← hparseval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Submodule.coe_inner, PiLp.inner_apply]
  unfold dotProduct subspaceONB
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- An orthonormal basis $\{h^{(j; 1)}\}_{j : \mathrm{Fin}(v - 1)}$ of $\mathcal{H}_1$. -/
noncomputable def onbH1 {w v : ℕ} (hvw : v ≤ w) : Fin (v - 1) → (Fin w → ℝ) :=
  subspaceONB (subspaceH1 w v) (finrank_subspaceH1 hvw)

theorem onbH1_mem_subspaceH1 {w v : ℕ} (hvw : v ≤ w) (j : Fin (v - 1)) :
    onbH1 hvw j ∈ subspaceH1 w v :=
  subspaceONB_mem (subspaceH1 w v) (finrank_subspaceH1 hvw) j

theorem dotProduct_onbH1 {w v : ℕ} (hvw : v ≤ w) (j k : Fin (v - 1)) :
    dotProduct (onbH1 hvw j) (onbH1 hvw k) = if j = k then 1 else 0 :=
  dotProduct_subspaceONB (subspaceH1 w v) (finrank_subspaceH1 hvw) j k

/-- Parseval's identity on $\mathcal{H}_1$:
$\sum_{j=1}^{v-1} \langle z, h^{(j; 1)} \rangle^2 = \|\Pi_1(z)\|_2^2$. -/
theorem sum_sq_dotProduct_onbH1 {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (z : Fin w → ℝ) :
    ∑ j : Fin (v - 1), (dotProduct z (onbH1 hvw j)) ^ 2 =
      ∑ x : Fin w, (projH1 w v z x) ^ 2 := by
  have hcongr :
      ∑ j : Fin (v - 1), (dotProduct z (onbH1 hvw j)) ^ 2 =
        ∑ j : Fin (v - 1), (dotProduct (projH1 w v z) (onbH1 hvw j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct_projH1_eq_of_mem_subspaceH1 (onbH1_mem_subspaceH1 hvw j)]
  rw [hcongr]
  exact sum_sq_dotProduct_subspaceONB_of_mem (subspaceH1 w v) (finrank_subspaceH1 hvw)
    (projH1_mem_subspaceH1 hv hvw z)

/-- An orthonormal basis $\{h^{(j; 2)}\}_{j : \mathrm{Fin}(w - v - 1)}$ of $\mathcal{H}_2$. -/
noncomputable def onbH2 {w v : ℕ} (hvw : v ≤ w) : Fin (w - v - 1) → (Fin w → ℝ) :=
  subspaceONB (subspaceH2 w v) (finrank_subspaceH2 hvw)

theorem onbH2_mem_subspaceH2 {w v : ℕ} (hvw : v ≤ w) (j : Fin (w - v - 1)) :
    onbH2 hvw j ∈ subspaceH2 w v :=
  subspaceONB_mem (subspaceH2 w v) (finrank_subspaceH2 hvw) j

theorem dotProduct_onbH2 {w v : ℕ} (hvw : v ≤ w) (j k : Fin (w - v - 1)) :
    dotProduct (onbH2 hvw j) (onbH2 hvw k) = if j = k then 1 else 0 :=
  dotProduct_subspaceONB (subspaceH2 w v) (finrank_subspaceH2 hvw) j k

/-- Parseval's identity on $\mathcal{H}_2$:
$\sum_{j=1}^{w-v-1} \langle z, h^{(j; 2)} \rangle^2 = \|\Pi_2(z)\|_2^2$. -/
theorem sum_sq_dotProduct_onbH2 {w v : ℕ} (hvw : v < w) (z : Fin w → ℝ) :
    ∑ j : Fin (w - v - 1), (dotProduct z (onbH2 hvw.le j)) ^ 2 =
      ∑ x : Fin w, (projH2 w v z x) ^ 2 := by
  have hcongr :
      ∑ j : Fin (w - v - 1), (dotProduct z (onbH2 hvw.le j)) ^ 2 =
        ∑ j : Fin (w - v - 1), (dotProduct (projH2 w v z) (onbH2 hvw.le j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct_projH2_eq_of_mem_subspaceH2 (onbH2_mem_subspaceH2 hvw.le j)]
  rw [hcongr]
  exact sum_sq_dotProduct_subspaceONB_of_mem (subspaceH2 w v) (finrank_subspaceH2 hvw.le)
    (projH2_mem_subspaceH2 hvw z)

/-- The canonical unit vector $h^{(1; 3)} = \frac{1}{\sqrt{v w (w - v)}} \mathrm{vecH3}(w, v)$
spanning $\mathcal{H}_3$. -/
noncomputable def unitVecH3 (w v : ℕ) : Fin w → ℝ :=
  (1 / Real.sqrt ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ)))) • vecH3 w v

theorem unitVecH3_mem_subspaceH3 (w v : ℕ) : unitVecH3 w v ∈ subspaceH3 w v :=
  Submodule.smul_mem _ _ (vecH3_mem_subspaceH3 w v)

theorem dotProduct_unitVecH3_self {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) :
    dotProduct (unitVecH3 w v) (unitVecH3 w v) = 1 := by
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  have hpos : 0 < (v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ)) := by
    rw [← hcast, ← dotProduct_vecH3_self hvw.le]
    exact dotProduct_vecH3_self_pos hv hvw
  rw [unitVecH3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_vecH3_self hvw.le, hcast]
  calc
    1 / Real.sqrt ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ))) *
        (1 / Real.sqrt ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ))) *
          ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ)))) =
      ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ))) /
        (Real.sqrt ((v : ℝ) * (w : ℝ) * ((w : ℝ) - (v : ℝ))) ^ 2) := by ring
    _ = 1 := by rw [Real.sq_sqrt hpos.le, div_self (ne_of_gt hpos)]

/-- Parseval's identity on $\mathcal{H}_3$:
$\langle z, h^{(1; 3)} \rangle^2 = \|\Pi_3(z)\|_2^2$. -/
theorem sq_dotProduct_unitVecH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (z : Fin w → ℝ) :
    (dotProduct z (unitVecH3 w v)) ^ 2 = ∑ x : Fin w, (projH3 w v z x) ^ 2 := by
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - (v : ℝ) := Nat.cast_sub hvw.le
  have hpos : 0 < dotProduct (vecH3 w v) (vecH3 w v) := dotProduct_vecH3_self_pos hv hvw
  have hnorm :
      ∑ x : Fin w, (projH3 w v z x) ^ 2 =
        (dotProduct z (vecH3 w v)) ^ 2 / dotProduct (vecH3 w v) (vecH3 w v) := by
    have hsum :
        ∑ x : Fin w, (projH3 w v z x) ^ 2 = dotProduct (projH3 w v z) (projH3 w v z) :=
      Finset.sum_congr rfl fun x _ ↦ sq (projH3 w v z x)
    rw [hsum, projH3_eq_dotProduct_div_smul_vecH3 hv hvw z, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    field_simp [ne_of_gt hpos]
  rw [hnorm, unitVecH3, dotProduct_smul, smul_eq_mul, mul_pow, one_div, inv_pow,
    Real.sq_sqrt (by rw [← hcast, ← dotProduct_vecH3_self hvw.le]; exact hpos.le),
    dotProduct_vecH3_self hvw.le, hcast, div_eq_inv_mul]

/-- The 1-element orthonormal basis family $\{h^{(1; 3)}\}$ of $\mathcal{H}_3$ indexed by
`Fin 1`. -/
noncomputable def onbH3 (w v : ℕ) : Fin 1 → (Fin w → ℝ) :=
  fun _ ↦ unitVecH3 w v

theorem onbH3_mem_subspaceH3 (w v : ℕ) (j : Fin 1) : onbH3 w v j ∈ subspaceH3 w v :=
  unitVecH3_mem_subspaceH3 w v

theorem dotProduct_onbH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (j k : Fin 1) :
    dotProduct (onbH3 w v j) (onbH3 w v k) = if j = k then 1 else 0 := by
  have hjk : j = k := Subsingleton.elim j k
  simp [hjk, onbH3, dotProduct_unitVecH3_self hv hvw]

/-- Parseval's identity on $\mathcal{H}_3$ indexed over `Fin 1`. -/
theorem sum_sq_dotProduct_onbH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (z : Fin w → ℝ) :
    ∑ j : Fin 1, (dotProduct z (onbH3 w v j)) ^ 2 = ∑ x : Fin w, (projH3 w v z x) ^ 2 := by
  rw [Fin.sum_univ_one]
  exact sq_dotProduct_unitVecH3 hv hvw z


end Papers.arxiv_2509_24173
