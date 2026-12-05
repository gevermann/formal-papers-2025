module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03974.Definitions

/-!
# Branch-and-Bound Node Regions, Objectives, Relaxations, and Dual Definitions

Definitions and elementary structural properties of branch-and-bound node feasible regions
$\mathcal{X}^\nu$, coordinate-wise node penalties $g_i^\nu$, extended-real node objectives $F^\nu$,
optimal node values $p^\nu$, convexified coordinate-wise penalties $\tilde{g}_i^\nu$, relaxed node
objectives $\tilde{F}^\nu$, relaxed optimal values $r^\nu$, and Fenchel–Rockafellar dual objectives
and suprema $d^\nu$ for the generic branch-and-bound framework of Elvira, Guyard, and Herzet
(`arXiv:2506.03974`).

## Main declarations

- **Node regions**: `nodeRegion`, `nodeRegion_def`, `mem_nodeRegion_iff`, `nodeRegion_empty_empty`,
  `nodeRegion_subset_of_subset`, `nodeRegion_eq_empty_of_not_disjoint`,
  `nodeRegion_eq_biUnion_compl`, `closure_nodeRegion_eq`.
- **Node penalties and objectives**: `nodeRegFun`, `nodeRegFun_def`, `nodeRegFun_apply`,
  `nodeRegFun_of_mem_left`, `nodeRegFun_of_mem_left_zero`, `nodeRegFun_of_mem_left_ne_zero`,
  `nodeRegFun_of_mem_right`, `nodeRegFun_of_mem_right_of_disjoint`, `nodeRegFun_of_notMem`,
  `nodeRegFun_empty_empty`, `nodeRegFun_nonneg`, `nodeRegFun_ne_bot`, `nodeRegFun_le_of_subset`,
  `nodeObjFun`, `nodeObjFun_eq`, `nodeObjFun_def`, `nodeObjFun_apply`, `nodeObjFun_empty_empty`,
  `nodeInf`, `nodeInf_def`, `nodeInf_le`, `le_nodeInf`, `nodeInf_empty_empty`,
  `nodeInf_le_of_subset`, `nodeInf_empty_empty_le_nodeInf`.
- **Convex and dual relaxations**: `nodeRelaxRegFun`, `nodeRelaxRegFun_def`,
  `nodeRelaxRegFun_apply`, `nodeRelaxRegFun_of_mem_left`, `nodeRelaxRegFun_of_mem_left_zero`,
  `nodeRelaxRegFun_of_mem_left_ne_zero`, `nodeRelaxRegFun_of_mem_right`,
  `nodeRelaxRegFun_of_mem_right_of_disjoint`, `nodeRelaxRegFun_of_notMem`,
  `nodeRelaxRegFun_le_nodeRegFun`, `nodeRelaxRegFun_nonneg`, `nodeRelaxRegFun_ne_bot`,
  `nodeRelaxObjFun`, `nodeRelaxObjFun_eq`, `nodeRelaxObjFun_def`, `nodeRelaxObjFun_apply`,
  `nodeRelaxObjFun_le_nodeObjFun`, `nodeRelaxInf`, `nodeRelaxInf_def`, `nodeRelaxInf_le`,
  `le_nodeRelaxInf`, `nodeDualObj`, `nodeDualObj_def`, `nodeDualObj_apply`, `nodeDualSup`,
  `nodeDualSup_def`, `le_nodeDualSup`, `nodeDualSup_le`.

## Source correspondence

- `sections/bnb.tex`:
  `\label{eq:region}`, `\label{prob:dual-node}`.
- `sections/proofs-existence.tex`:
  `\label{eq:proof:equivalence-problems-l0:ingredient:szd Fnu}`,
  `\label{eq:proof:equivalence-problems-l0:ingredient:covering pset}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2506_03974

private lemma innerₗ_flip_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).flip = innerₗ E :=
  LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ real_inner_comm a b

/-! ### Branch-and-bound node regions, objectives, relaxations, and duals -/

section NodeDefinitions

/-- Feasible region $\mathcal{X}^\nu = \{x \in \mathbb{R}^n \mid x_{\mathcal{S}_0} = 0,\
x_{\mathcal{S}_1} \ne 0\}$ associated with a branch-and-bound node
$\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
def nodeRegion {n : ℕ} (S₀ S₁ : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i ∈ S₀, x i = 0) ∧ (∀ i ∈ S₁, x i ≠ 0)}

/-- Definitional unfolding of `nodeRegion`. -/
theorem nodeRegion_def {n : ℕ} (S₀ S₁ : Finset (Fin n)) :
    nodeRegion S₀ S₁ = {x | (∀ i ∈ S₀, x i = 0) ∧ (∀ i ∈ S₁, x i ≠ 0)} := by rfl

/-- Membership characterization for `nodeRegion`. -/
@[simp, grind =] theorem mem_nodeRegion_iff {n : ℕ} (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ nodeRegion S₀ S₁ ↔ (∀ i ∈ S₀, x i = 0) ∧ (∀ i ∈ S₁, x i ≠ 0) := by rfl

/-- At the root node $(\emptyset, \emptyset)$, `nodeRegion ∅ ∅` is the entire space
$\mathbb{R}^n$. -/
@[simp] theorem nodeRegion_empty_empty (n : ℕ) :
    nodeRegion (∅ : Finset (Fin n)) ∅ = Set.univ := by
  ext x
  simp

/-- Monotonicity of `nodeRegion`: enlarging the index sets shrinks the feasible region. -/
theorem nodeRegion_subset_of_subset {n : ℕ} {S₀ S₁ S₀' S₁' : Finset (Fin n)}
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁') :
    nodeRegion S₀' S₁' ⊆ nodeRegion S₀ S₁ := fun _ hx ↦
  ⟨fun i hi ↦ hx.1 i (hsub₀ hi), fun i hi ↦ hx.2 i (hsub₁ hi)⟩

/-- If $\mathcal{S}_0$ and $\mathcal{S}_1$ are not disjoint, then `nodeRegion S₀ S₁` is empty. -/
theorem nodeRegion_eq_empty_of_not_disjoint {n : ℕ} {S₀ S₁ : Finset (Fin n)}
    (hnot : ¬ Disjoint S₀ S₁) : nodeRegion S₀ S₁ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.not_disjoint_iff] at hnot
  obtain ⟨i, hi₀, hi₁⟩ := hnot
  exact hx.2 i hi₁ (hx.1 i hi₀)

/-- Partition of a node feasible region $\mathcal{X}^\nu$ into leaf regions
$\mathcal{X}^{(\mathcal{S}_0', \mathcal{S}_0'^{\mathrm{c}})}$ over all full partitions
$\mathcal{S}_0 \subseteq \mathcal{S}_0'$ with $\mathcal{S}_1 \subseteq \mathcal{S}_0'^{\mathrm{c}}$.
-/
theorem nodeRegion_eq_biUnion_compl {n : ℕ} (S₀ S₁ : Finset (Fin n)) :
    nodeRegion S₀ S₁ =
      ⋃ (S₀' : Finset (Fin n)) (_ : S₀ ⊆ S₀' ∧ S₁ ⊆ S₀'ᶜ), nodeRegion S₀' S₀'ᶜ := by
  ext x
  simp only [mem_nodeRegion_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx₀, hx₁⟩
    refine ⟨Finset.univ.filter (fun i : Fin n ↦ x i = 0), ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp [hx₀ i hi]
    · simp [hx₁ i hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    · simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
  · rintro ⟨S₀', ⟨hsub₀, hsub₁⟩, hx₀, hx₁⟩
    exact ⟨fun i hi ↦ hx₀ i (hsub₀ hi), fun i hi ↦ hx₁ i (hsub₁ hi)⟩

/-- Closure of a branch-and-bound node feasible region: when
$\mathcal{S}_0 \cap \mathcal{S}_1 = \emptyset$,
$\mathrm{cl}(\mathcal{X}^\nu) = \{x \in \mathbb{R}^n \mid x_{\mathcal{S}_0} = 0\}$. -/
theorem closure_nodeRegion_eq {n : ℕ} {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) :
    closure (nodeRegion S₀ S₁) = {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ S₀, x i = 0} := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i ∈ S₀, x i = 0}
  have hsub : nodeRegion S₀ S₁ ⊆ K := fun _ hx ↦ hx.1
  have hK_eq : K = ⋂ i ∈ S₀, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' {(0 : ℝ)} := by
    ext x
    simp [K]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact isClosed_biInter fun i _ ↦ isClosed_singleton.preimage (EuclideanSpace.proj i).continuous
  refine le_antisymm (closure_minimal hsub hK_closed) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := ε / (2 * (n + 1))
  have hδ_pos : 0 < δ := by positivity
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S₁ ∧ x i = 0 then δ else x i)
  refine ⟨y, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · have hi₁ : i ∉ S₁ := Finset.disjoint_left.1 hdisj hi
    simp [y, hi₁, hx i hi]
  · by_cases hxi : x i = 0
    · simp [y, hi, hxi, hδ_pos.ne']
    · simp [y, hi, hxi]
  · rw [EuclideanSpace.dist_eq]
    have hsum_le : (∑ i : Fin n, dist (x i) (y i) ^ 2) ≤ n * δ ^ 2 := by
      have hterm : ∀ i : Fin n, dist (x i) (y i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
        by_cases hcond : i ∈ S₁ ∧ x i = 0
        · simp [y, hcond, Real.dist_eq, abs_of_pos hδ_pos]
        · simp [y, hcond, sq_nonneg δ]
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp)
    have hlt_eps_sq : n * δ ^ 2 < ε ^ 2 := by
      have hn_lt : (n : ℝ) < (n + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have h1 : (n : ℝ) * δ ^ 2 < (n + 1) ^ 2 * δ ^ 2 := mul_lt_mul_of_pos_right hn_lt hδ_sq_pos
      have h2 : (n + 1 : ℝ) ^ 2 * δ ^ 2 = ε ^ 2 / 4 := by
        dsimp only [δ]
        field_simp
        ring
      linarith [sq_pos_of_pos hε]
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (hsum_le.trans_lt hlt_eps_sq)

/-- Coordinate-wise extended-real penalty $g_i^\nu$ at node
$\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
noncomputable def nodeRegFun (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) : EReal :=
  if i ∈ S₀ then (if x = 0 then 0 else ⊤)
  else if i ∈ S₁ then h x + (lam : EReal)
  else regFun h lam x

/-- Definitional unfolding of `nodeRegFun`. -/
theorem nodeRegFun_def (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x =
      (if i ∈ S₀ then (if x = 0 then 0 else ⊤)
      else if i ∈ S₁ then h x + (lam : EReal)
      else regFun h lam x) := by rfl

/-- Pointwise evaluation of `nodeRegFun`. -/
theorem nodeRegFun_apply (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x =
      (if i ∈ S₀ then (if x = 0 then 0 else ⊤)
      else if i ∈ S₁ then h x + (lam : EReal)
      else regFun h lam x) := by rfl

/-- Evaluation of `nodeRegFun` for an index $i \in \mathcal{S}_0$. -/
theorem nodeRegFun_of_mem_left (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x = if x = 0 then 0 else ⊤ := by
  simp [nodeRegFun_apply, hi]

/-- At $x = 0$, `nodeRegFun` vanishes for every $i \in \mathcal{S}_0$. -/
@[simp] theorem nodeRegFun_of_mem_left_zero (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) :
    nodeRegFun h lam S₀ S₁ i 0 = 0 := by
  simp [nodeRegFun_apply, hi]

/-- For $x \ne 0$ and $i \in \mathcal{S}_0$, `nodeRegFun` takes the value $+\infty$. -/
@[simp] theorem nodeRegFun_of_mem_left_ne_zero (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) {x : ℝ} (hx : x ≠ 0) :
    nodeRegFun h lam S₀ S₁ i x = ⊤ := by
  simp [nodeRegFun_apply, hi, hx]

/-- Evaluation of `nodeRegFun` for $i \in \mathcal{S}_1 \setminus \mathcal{S}_0$. -/
theorem nodeRegFun_of_mem_right (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi₀ : i ∉ S₀) (hi₁ : i ∈ S₁) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x = h x + (lam : EReal) := by
  simp [nodeRegFun_apply, hi₀, hi₁]

/-- Evaluation of `nodeRegFun` for $i \in \mathcal{S}_1$ when
$\mathcal{S}_0 \cap \mathcal{S}_1 = \emptyset$. -/
theorem nodeRegFun_of_mem_right_of_disjoint (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) {i : Fin n} (hi₁ : i ∈ S₁) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x = h x + (lam : EReal) :=
  nodeRegFun_of_mem_right h lam (Finset.disjoint_right.1 hdisj hi₁) hi₁ x

/-- Evaluation of `nodeRegFun` for a free coordinate $i \notin \mathcal{S}_0 \cup \mathcal{S}_1$.
-/
theorem nodeRegFun_of_notMem (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi₀ : i ∉ S₀) (hi₁ : i ∉ S₁) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x = regFun h lam x := by
  simp [nodeRegFun_apply, hi₀, hi₁]

/-- At the root node $(\emptyset, \emptyset)$, `nodeRegFun` reduces to `regFun`. -/
@[simp] theorem nodeRegFun_empty_empty (h : ℝ → EReal) (lam : ℝ) {n : ℕ} (i : Fin n) (x : ℝ) :
    nodeRegFun h lam (∅ : Finset (Fin n)) ∅ i x = regFun h lam x := by
  simp [nodeRegFun_apply]

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, `nodeRegFun` is nonnegative everywhere. -/
theorem nodeRegFun_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    0 ≤ nodeRegFun h lam S₀ S₁ i x := by
  rw [nodeRegFun_apply]
  split_ifs with hi₀ hx hi₁
  · exact le_rfl
  · exact le_top
  · exact add_nonneg (hh.nonneg x) (EReal.coe_nonneg.2 hlam)
  · exact regFun_nonneg_of_isZeroMinimized hh hlam x

/-- Under `IsZeroMinimized`, `nodeRegFun` never takes the value $-\infty$. -/
theorem nodeRegFun_ne_bot {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ)
    {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x ≠ ⊥ := by
  rw [nodeRegFun_apply]
  split_ifs with hi₀ hx hi₁
  · simp
  · simp
  · exact EReal.add_ne_bot_iff.2 ⟨hh.ne_bot x, EReal.coe_ne_bot lam⟩
  · rw [regFun_apply]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.mul_ne_bot _ _ |>.2
      ⟨.inl (EReal.coe_ne_bot lam), .inr (l0Norm_ne_bot x),
        .inl (EReal.coe_ne_top lam), .inr (l0Norm_ne_top x)⟩, hh.ne_bot x⟩

/-- Coordinate-wise monotonicity of `nodeRegFun` under node refinement. -/
theorem nodeRegFun_le_of_subset {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) {n : ℕ} {S₀ S₁ S₀' S₁' : Finset (Fin n)} (hdisj' : Disjoint S₀' S₁')
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁') (i : Fin n) (x : ℝ) :
    nodeRegFun h lam S₀ S₁ i x ≤ nodeRegFun h lam S₀' S₁' i x := by
  by_cases hi₀ : i ∈ S₀
  · rw [nodeRegFun_of_mem_left h lam hi₀ x, nodeRegFun_of_mem_left h lam (hsub₀ hi₀) x]
  · by_cases hi₁ : i ∈ S₁
    · have hi₀' : i ∉ S₀' := Finset.disjoint_right.1 hdisj' (hsub₁ hi₁)
      rw [nodeRegFun_of_mem_right h lam hi₀ hi₁ x,
        nodeRegFun_of_mem_right h lam hi₀' (hsub₁ hi₁) x]
    · rw [nodeRegFun_of_notMem h lam hi₀ hi₁ x]
      by_cases hi₀' : i ∈ S₀'
      · rw [nodeRegFun_of_mem_left h lam hi₀' x]
        by_cases hx : x = 0
        · subst hx
          simp [hh.apply_zero]
        · simp [hx]
      · by_cases hi₁' : i ∈ S₁'
        · rw [nodeRegFun_of_mem_right h lam hi₀' hi₁' x]
          exact regFun_le_add_const hlam x
        · rw [nodeRegFun_of_notMem h lam hi₀' hi₁' x]

/-- Extended-real node objective $F^\nu(x) = f(Ax) + \sum_{i=1}^n g_i^\nu(x_i)$ associated with
node $\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
noncomputable def nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  f (A x) + ∑ i : Fin n, nodeRegFun h lam S₀ S₁ i (x i)

/-- Unapplied function equality for `nodeObjFun`. -/
theorem nodeObjFun_eq {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeObjFun f A h lam S₀ S₁ =
      fun x ↦ f (A x) + ∑ i : Fin n, nodeRegFun h lam S₀ S₁ i (x i) := by rfl

/-- Definitional unfolding of `nodeObjFun`. -/
theorem nodeObjFun_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeObjFun f A h lam S₀ S₁ x =
      f (A x) + ∑ i : Fin n, nodeRegFun h lam S₀ S₁ i (x i) := by rfl

/-- Pointwise evaluation of `nodeObjFun`. -/
theorem nodeObjFun_apply {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeObjFun f A h lam S₀ S₁ x =
      f (A x) + ∑ i : Fin n, nodeRegFun h lam S₀ S₁ i (x i) := by rfl

/-- At the root node $(\emptyset, \emptyset)$, `nodeObjFun` reduces to the global objective
$f(Ax) + \sum_{i=1}^n g(x_i)$. -/
@[simp] theorem nodeObjFun_empty_empty {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nodeObjFun f A h lam ∅ ∅ x = f (A x) + ∑ i : Fin n, regFun h lam (x i) := by
  simp [nodeObjFun_apply]

/-- Optimal node objective value $p^\nu = \inf_{x \in \mathcal{X}^\nu} f(Ax) + \sum_{i=1}^n
g(x_i)$ over the node feasible region $\mathcal{X}^\nu$. -/
noncomputable def nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ nodeRegion S₀ S₁),
    f (A x) + ∑ i : Fin n, regFun h lam (x i)

/-- Definitional unfolding of `nodeInf`. -/
theorem nodeInf_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeInf f A h lam S₀ S₁ =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ nodeRegion S₀ S₁),
        f (A x) + ∑ i : Fin n, regFun h lam (x i) := by rfl

/-- Any feasible point $x \in \mathcal{X}^\nu$ upper-bounds `nodeInf`. -/
theorem nodeInf_le {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nodeRegion S₀ S₁) :
    nodeInf f A h lam S₀ S₁ ≤ f (A x) + ∑ i : Fin n, regFun h lam (x i) :=
  (iInf_le (fun _ : x ∈ nodeRegion S₀ S₁ ↦
    f (A x) + ∑ i : Fin n, regFun h lam (x i)) hx).trans'
    (iInf_le (fun y : EuclideanSpace ℝ (Fin n) ↦
      ⨅ (_ : y ∈ nodeRegion S₀ S₁), f (A y) + ∑ i : Fin n, regFun h lam (y i)) x)

/-- Any lower bound on the objective over $\mathcal{X}^\nu$ lower-bounds `nodeInf`. -/
theorem le_nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) {a : EReal}
    (ha : ∀ x ∈ nodeRegion S₀ S₁, a ≤ f (A x) + ∑ i : Fin n, regFun h lam (x i)) :
    a ≤ nodeInf f A h lam S₀ S₁ :=
  le_iInf fun x ↦ le_iInf fun hx ↦ ha x hx

/-- At the root node $(\emptyset, \emptyset)$, `nodeInf` equals the unconstrained global infimum
$p^\star = \inf_{x \in \mathbb{R}^n} f(Ax) + \sum_{i=1}^n g(x_i)$. -/
@[simp] theorem nodeInf_empty_empty {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) :
    nodeInf f A h lam ∅ ∅ =
      ⨅ x : EuclideanSpace ℝ (Fin n), f (A x) + ∑ i : Fin n, regFun h lam (x i) := by
  rw [nodeInf_def]
  refine iInf_congr fun x ↦ ?_
  simp

/-- Monotonicity of `nodeInf`: refining a node ($\mathcal{S}_0 \subseteq \mathcal{S}_0'$ and
$\mathcal{S}_1 \subseteq \mathcal{S}_1'$) can only increase the optimal node value. -/
theorem nodeInf_le_of_subset {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) {S₀ S₁ S₀' S₁' : Finset (Fin n)}
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁') :
    nodeInf f A h lam S₀ S₁ ≤ nodeInf f A h lam S₀' S₁' :=
  le_nodeInf f A h lam S₀' S₁' fun _ hx ↦
    nodeInf_le f A h lam S₀ S₁ (nodeRegion_subset_of_subset hsub₀ hsub₁ hx)

/-- The root infimum $p^\star$ lower-bounds every node infimum $p^\nu$. -/
theorem nodeInf_empty_empty_le_nodeInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeInf f A h lam ∅ ∅ ≤ nodeInf f A h lam S₀ S₁ :=
  nodeInf_le_of_subset f A h lam (Finset.empty_subset S₀) (Finset.empty_subset S₁)

/-- Convexified coordinate-wise penalty $\tilde{g}_i^\nu$ at node
$\nu = (\mathcal{S}_0, \mathcal{S}_1)$, replacing $g$ by $g^{\star\star}$ on free coordinates. -/
noncomputable def nodeRelaxRegFun (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) : EReal :=
  if i ∈ S₀ then (if x = 0 then 0 else ⊤)
  else if i ∈ S₁ then h x + (lam : EReal)
  else biconjugate (regFun h lam) x

/-- Definitional unfolding of `nodeRelaxRegFun`. -/
theorem nodeRelaxRegFun_def (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x =
      (if i ∈ S₀ then (if x = 0 then 0 else ⊤)
      else if i ∈ S₁ then h x + (lam : EReal)
      else biconjugate (regFun h lam) x) := by rfl

/-- Pointwise evaluation of `nodeRelaxRegFun`. -/
theorem nodeRelaxRegFun_apply (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x =
      (if i ∈ S₀ then (if x = 0 then 0 else ⊤)
      else if i ∈ S₁ then h x + (lam : EReal)
      else biconjugate (regFun h lam) x) := by rfl

/-- Evaluation of `nodeRelaxRegFun` for an index $i \in \mathcal{S}_0$. -/
theorem nodeRelaxRegFun_of_mem_left (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x = if x = 0 then 0 else ⊤ := by
  simp [nodeRelaxRegFun_apply, hi]

/-- At $x = 0$, `nodeRelaxRegFun` vanishes for every $i \in \mathcal{S}_0$. -/
@[simp] theorem nodeRelaxRegFun_of_mem_left_zero (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) :
    nodeRelaxRegFun h lam S₀ S₁ i 0 = 0 := by
  simp [nodeRelaxRegFun_apply, hi]

/-- For $x \ne 0$ and $i \in \mathcal{S}_0$, `nodeRelaxRegFun` takes the value $+\infty$. -/
@[simp] theorem nodeRelaxRegFun_of_mem_left_ne_zero (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi : i ∈ S₀) {x : ℝ} (hx : x ≠ 0) :
    nodeRelaxRegFun h lam S₀ S₁ i x = ⊤ := by
  simp [nodeRelaxRegFun_apply, hi, hx]

/-- Evaluation of `nodeRelaxRegFun` for $i \in \mathcal{S}_1 \setminus \mathcal{S}_0$. -/
theorem nodeRelaxRegFun_of_mem_right (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi₀ : i ∉ S₀) (hi₁ : i ∈ S₁) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x = h x + (lam : EReal) := by
  simp [nodeRelaxRegFun_apply, hi₀, hi₁]

/-- Evaluation of `nodeRelaxRegFun` for $i \in \mathcal{S}_1$ when
$\mathcal{S}_0 \cap \mathcal{S}_1 = \emptyset$. -/
theorem nodeRelaxRegFun_of_mem_right_of_disjoint (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) {i : Fin n} (hi₁ : i ∈ S₁) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x = h x + (lam : EReal) :=
  nodeRelaxRegFun_of_mem_right h lam (Finset.disjoint_right.1 hdisj hi₁) hi₁ x

/-- Evaluation of `nodeRelaxRegFun` for a free coordinate
$i \notin \mathcal{S}_0 \cup \mathcal{S}_1$. -/
theorem nodeRelaxRegFun_of_notMem (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    {S₀ S₁ : Finset (Fin n)} {i : Fin n} (hi₀ : i ∉ S₀) (hi₁ : i ∉ S₁) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x = biconjugate (regFun h lam) x := by
  simp [nodeRelaxRegFun_apply, hi₀, hi₁]

/-- Coordinate-wise relaxation inequality $\tilde{g}_i^\nu(x) \le g_i^\nu(x)$ everywhere. -/
theorem nodeRelaxRegFun_le_nodeRegFun (h : ℝ → EReal) (lam : ℝ) {n : ℕ}
    (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x ≤ nodeRegFun h lam S₀ S₁ i x := by
  by_cases hi₀ : i ∈ S₀
  · rw [nodeRelaxRegFun_of_mem_left h lam hi₀ x, nodeRegFun_of_mem_left h lam hi₀ x]
  · by_cases hi₁ : i ∈ S₁
    · rw [nodeRelaxRegFun_of_mem_right h lam hi₀ hi₁ x, nodeRegFun_of_mem_right h lam hi₀ hi₁ x]
    · rw [nodeRelaxRegFun_of_notMem h lam hi₀ hi₁ x, nodeRegFun_of_notMem h lam hi₀ hi₁ x,
        biconjugate_apply]
      simpa [innerₗ_flip_eq ℝ] using
        TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ ℝ) (regFun h lam) x

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, `nodeRelaxRegFun` is nonnegative everywhere. -/
theorem nodeRelaxRegFun_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    0 ≤ nodeRelaxRegFun h lam S₀ S₁ i x := by
  rw [nodeRelaxRegFun_apply]
  split_ifs with hi₀ hx hi₁
  · exact le_rfl
  · exact le_top
  · exact add_nonneg (hh.nonneg x) (EReal.coe_nonneg.2 hlam)
  · exact biconjugate_regFun_nonneg hh hlam x

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, `nodeRelaxRegFun` never takes the value
$-\infty$. -/
theorem nodeRelaxRegFun_ne_bot {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) (x : ℝ) :
    nodeRelaxRegFun h lam S₀ S₁ i x ≠ ⊥ := fun hbot ↦
  absurd (hbot ▸ nodeRelaxRegFun_nonneg hh hlam S₀ S₁ i x)
    (not_le_of_gt (EReal.bot_lt_coe 0))

/-- Convexified node objective $\tilde{F}^\nu(x) = f(Ax) + \sum_{i=1}^n \tilde{g}_i^\nu(x_i)$
associated with node $\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
noncomputable def nodeRelaxObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  f (A x) + ∑ i : Fin n, nodeRelaxRegFun h lam S₀ S₁ i (x i)

/-- Unapplied function equality for `nodeRelaxObjFun`. -/
theorem nodeRelaxObjFun_eq {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeRelaxObjFun f A h lam S₀ S₁ =
      fun x ↦ f (A x) + ∑ i : Fin n, nodeRelaxRegFun h lam S₀ S₁ i (x i) := by rfl

/-- Definitional unfolding of `nodeRelaxObjFun`. -/
theorem nodeRelaxObjFun_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObjFun f A h lam S₀ S₁ x =
      f (A x) + ∑ i : Fin n, nodeRelaxRegFun h lam S₀ S₁ i (x i) := by rfl

/-- Pointwise evaluation of `nodeRelaxObjFun`. -/
theorem nodeRelaxObjFun_apply {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObjFun f A h lam S₀ S₁ x =
      f (A x) + ∑ i : Fin n, nodeRelaxRegFun h lam S₀ S₁ i (x i) := by rfl

/-- Pointwise relaxation bound $\tilde{F}^\nu(x) \le F^\nu(x)$ everywhere on $\mathbb{R}^n$. -/
theorem nodeRelaxObjFun_le_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObjFun f A h lam S₀ S₁ x ≤ nodeObjFun f A h lam S₀ S₁ x := by
  rw [nodeRelaxObjFun_apply, nodeObjFun_apply]
  exact add_le_add_right
    (Finset.sum_le_sum fun i _ ↦ nodeRelaxRegFun_le_nodeRegFun h lam S₀ S₁ i (x i))
    (f (A x))

/-- Optimal value $r^\nu = \inf_{x \in \mathbb{R}^n} \tilde{F}^\nu(x)$ of the convex node
relaxation at node $\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
noncomputable def nodeRelaxInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n), nodeRelaxObjFun f A h lam S₀ S₁ x

/-- Definitional unfolding of `nodeRelaxInf`. -/
theorem nodeRelaxInf_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeRelaxInf f A h lam S₀ S₁ =
      ⨅ x : EuclideanSpace ℝ (Fin n), nodeRelaxObjFun f A h lam S₀ S₁ x := by rfl

/-- Every point $x \in \mathbb{R}^n$ upper-bounds `nodeRelaxInf`. -/
theorem nodeRelaxInf_le {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxInf f A h lam S₀ S₁ ≤ nodeRelaxObjFun f A h lam S₀ S₁ x :=
  iInf_le (nodeRelaxObjFun f A h lam S₀ S₁) x

/-- Any global lower bound on `nodeRelaxObjFun` lower-bounds `nodeRelaxInf`. -/
theorem le_nodeRelaxInf {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) {a : EReal}
    (ha : ∀ x, a ≤ nodeRelaxObjFun f A h lam S₀ S₁ x) :
    a ≤ nodeRelaxInf f A h lam S₀ S₁ :=
  le_iInf ha

/-- Fenchel–Rockafellar dual objective
$-f^\star(-u) - \sum_{i=1}^n (\tilde{g}_i^\nu)^\star(\langle a_i, u \rangle)$ associated with
the convex relaxation at node $\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
noncomputable def nodeDualObj {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EReal :=
  -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u)) -
    ∑ i : Fin n, TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i)
      (inner ℝ (A (EuclideanSpace.single i 1)) u)

/-- Definitional unfolding of `nodeDualObj`. -/
theorem nodeDualObj_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualObj f A h lam S₀ S₁ u =
      -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u)) -
        ∑ i : Fin n, TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i)
          (inner ℝ (A (EuclideanSpace.single i 1)) u) := by rfl

/-- Pointwise evaluation of `nodeDualObj`. -/
theorem nodeDualObj_apply {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualObj f A h lam S₀ S₁ u =
      -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f (-u)) -
        ∑ i : Fin n, TauCeti.fenchelConjugate (innerₗ ℝ) (nodeRelaxRegFun h lam S₀ S₁ i)
          (inner ℝ (A (EuclideanSpace.single i 1)) u) := by rfl

/-- Fenchel–Rockafellar dual supremum $d^\nu = \sup_{u \in \mathbb{R}^m} \bigl(-f^\star(-u) -
\sum_{i=1}^n (\tilde{g}_i^\nu)^\star(\langle a_i, u \rangle)\bigr)$ at node
$\nu = (\mathcal{S}_0, \mathcal{S}_1)$. -/
noncomputable def nodeDualSup {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) : EReal :=
  ⨆ u : EuclideanSpace ℝ (Fin m), nodeDualObj f A h lam S₀ S₁ u

/-- Definitional unfolding of `nodeDualSup`. -/
theorem nodeDualSup_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    nodeDualSup f A h lam S₀ S₁ =
      ⨆ u : EuclideanSpace ℝ (Fin m), nodeDualObj f A h lam S₀ S₁ u := by rfl

/-- Evaluating `nodeDualObj` at any $u \in \mathbb{R}^m$ lower-bounds `nodeDualSup`. -/
theorem le_nodeDualSup {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    nodeDualObj f A h lam S₀ S₁ u ≤ nodeDualSup f A h lam S₀ S₁ :=
  le_iSup (nodeDualObj f A h lam S₀ S₁) u

/-- Any global upper bound on `nodeDualObj` upper-bounds `nodeDualSup`. -/
theorem nodeDualSup_le {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) {b : EReal}
    (hb : ∀ u, nodeDualObj f A h lam S₀ S₁ u ≤ b) :
    nodeDualSup f A h lam S₀ S₁ ≤ b :=
  iSup_le hb

end NodeDefinitions

end Papers.arxiv_2506_03974
