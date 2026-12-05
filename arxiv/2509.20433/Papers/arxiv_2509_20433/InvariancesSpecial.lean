module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.CanonicalDefs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Interventional Invariance of Converting Directed Edges to Special Edges (`ToSpecial`)

This module proves Proposition 4 (`lemma_interchangeedges`, Section 4.4 and Appendix B.4) of
`arXiv:2509.20433`, showing that replacing visible edges `a → b` whose tail has a selected child
and whose head has a marginalized parent with special edges `a → s_{ab} ← m_{ab} → b` preserves
Observe&Do interventional equivalence and establishes `CausalGraph.IsToSpecial`. It also provides
finite-product and posterior-kernel lemmas shared across the canonicalization stages.

## Main declarations

- `Papers.«arxiv-2509.20433».obsAndDoEquiv_toSpecialAt_core`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_toSpecial`
- `Papers.«arxiv-2509.20433».isToSpecial_toSpecial`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section 4.4 (`lemma_interchangeedges`) and
  `supp_arXiv.tex`, Appendix B.4.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

/-- Factor a product over `CausalVertex V M S` into products over `V`, `M`, and `S`. -/
lemma prod_causalVertex {V M S : Type u} [Fintype V] [Fintype M] [Fintype S]
    (f : CausalVertex V M S → ℝ) : (∏ w : CausalVertex V M S, f w) =
      (∏ a : V, f (.vis a)) * (∏ m : M, f (.marg m)) * (∏ s : S, f (.sel s)) := by
  have heq := Fintype.prod_equiv (causalVertexEquivSum V M S) f
    (fun x ↦ f ((causalVertexEquivSum V M S).symm x)) fun _ ↦ by rw [Equiv.symm_apply_apply]
  have hv : ∀ a, (causalVertexEquivSum V M S).symm (.inl a) = .vis a := fun a ↦
    (causalVertexEquivSum V M S).symm_apply_eq.mpr (causalVertexEquivSum_vis a).symm
  have hm : ∀ m, (causalVertexEquivSum V M S).symm (.inr (.inl m)) = .marg m := fun m ↦
    (causalVertexEquivSum V M S).symm_apply_eq.mpr (causalVertexEquivSum_marg m).symm
  have hs : ∀ s, (causalVertexEquivSum V M S).symm (.inr (.inr s)) = .sel s := fun s ↦
    (causalVertexEquivSum V M S).symm_apply_eq.mpr (causalVertexEquivSum_sel s).symm
  rw [heq, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]; simp_rw [hv, hm, hs]

/-- Rewrite a product over `Finset.univ.erase i₀` as a subtype product over `{j // j ≠ i₀}`. -/
lemma prod_erase_eq_subtype {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (f : ι → ℝ) :
    (∏ j ∈ Finset.univ.erase i₀, f j) = ∏ j : {j : ι // j ≠ i₀}, f j.1 := by
  let emb : {j : ι // j ∈ Finset.univ.erase i₀} ≃ {j : ι // j ≠ i₀} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Finset.prod_attach (Finset.univ.erase i₀)]; exact Fintype.prod_equiv emb _ _ fun _ ↦ rfl

/-- Product of two independent finite probability distributions is a probability distribution. -/
lemma isProbDist_prod {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    {p₁ : β₁ → ℝ} {p₂ : β₂ → ℝ} (h₁ : IsProbDist p₁) (h₂ : IsProbDist p₂) :
    IsProbDist (fun x : β₁ × β₂ ↦ p₁ x.1 * p₂ x.2) := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ mul_nonneg (h₁.nonneg x.1) (h₂.nonneg x.2), ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, h₂.sum_eq_one, mul_one, h₁.sum_eq_one]

/-- Indexed product of finite probability distributions on a Pi type. -/
lemma isProbDist_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    {p : ∀ i, β i → ℝ} (hp : ∀ i, IsProbDist (p i)) :
    IsProbDist (fun f : (∀ i, β i) ↦ ∏ i, p i (f i)) :=
  isProbDist_iff.mpr ⟨fun f ↦ Finset.prod_nonneg fun i _ ↦ (hp i).nonneg (f i),
    by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (hp i).sum_eq_one⟩

/-- Normalized posterior distribution of a nonnegative weight `w`, defaulting to `unifDist`. -/
noncomputable def posteriorDist {β : Type*} [Fintype β] (w : β → ℝ) (x : β) : ℝ :=
  @ite ℝ (0 < ∑ y, w y) (Classical.propDecidable _) (w x / ∑ y, w y) (unifDist β x)

/-- Pointwise evaluation formula for `posteriorDist`. -/
lemma posteriorDist_apply {β : Type*} [Fintype β] (w : β → ℝ) (x : β) : posteriorDist w x =
    @ite ℝ (0 < ∑ y, w y) (Classical.propDecidable _) (w x / ∑ y, w y) (unifDist β x) := by rfl

/-- `posteriorDist w` is a valid probability distribution on any nonempty finite type. -/
lemma isProbDist_posteriorDist {β : Type*} [Fintype β] [Nonempty β] {w : β → ℝ}
    (hw : ∀ x, 0 ≤ w x) : IsProbDist (posteriorDist w) := by
  rw [funext (posteriorDist_apply w)]; split_ifs with hpos
  · exact isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (hw x) hpos.le,
      by rw [← Finset.sum_div, div_self hpos.ne']⟩
  · exact isProbDist_unifDist β

/-- Multiplying `posteriorDist w x` by `∑ y, w y` recovers `w x` under sums. -/
lemma sum_posteriorDist_mul {β : Type*} [Fintype β] {w : β → ℝ} (hw : ∀ x, 0 ≤ w x)
    (R : β → ℝ) : ∑ x : β, (posteriorDist w x * ∑ y, w y) * R x = ∑ x : β, w x * R x := by
  simp_rw [posteriorDist_apply]; split_ifs with hpos
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_mul_cancel₀ _ hpos.ne']
  · have hzero : ∑ y, w y = 0 := le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun y _ ↦ hw y)
    have hw0 : ∀ x, w x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hw y).mp hzero x (Finset.mem_univ x)
    simp [hw0]

/-- Upper bound `indEq x y ≤ 1` for the equality indicator. -/
lemma indEq_le_one {β : Type*} (x y : β) : indEq x y ≤ 1 := by
  classical rw [indEq_eq_ite]; split_ifs <;> norm_num

/-- `bernoulliULift (p * q)` is a valid probability distribution for `p, q ∈ [0, 1]`. -/
lemma isProbDist_bernoulli_mul {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : IsProbDist (bernoulliULift.{w} (p * q)) :=
  isProbDist_bernoulliULift (mul_nonneg hp0 hq0) ((mul_le_of_le_one_right hp0 hq1).trans hp1)

/-- Finite product of `[0, 1]`-valued real factors lies in `(-∞, 1]`. -/
lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_of_le_one_right (h0 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))).trans (h1 a (Finset.mem_insert_self a s))

/-- Nonemptiness of `smiPairs P` witnesses that every visible state space `α a` is nonempty. -/
lemma nonempty_vis_of_smiPairs_nonempty {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] {P : CausalParam G α} (hne : (smiPairs P).Nonempty) :
    ∀ a : V, Nonempty (α a) := by
  classical
  obtain ⟨⟨_, _⟩, hmem⟩ := hne
  obtain ⟨x₀⟩ := (isProbMass_iff_isProbDist.mp (mem_smiPairs_iff.mp hmem).1).nonempty
  exact fun a ↦ ⟨x₀ a⟩

/-- Split a dependent function `∀ i, β i` into coordinate `i₀` and `{j // j ≠ i₀}`. -/
def splitPiEquiv {ι : Type*} [DecidableEq ι] (β : ι → Type*) (i₀ : ι) :
    β i₀ × (∀ j : {j : ι // j ≠ i₀}, β j.1) ≃ (∀ i, β i) where
  toFun p i := if h : i = i₀ then cast (congrArg β h.symm) p.1 else p.2 ⟨i, h⟩
  invFun f := (f i₀, fun j ↦ f j.1)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext
    · dsimp only; split_ifs with h <;> [rfl; exact (h rfl).elim]
    · rename_i j; dsimp only; split_ifs with h <;> [exact (j.2 h).elim; rfl]
  right_inv f := by funext i; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl

/-- Evaluation of `splitPiEquiv β i₀ (x, g)` at `i₀`. -/
lemma splitPiEquiv_self {ι : Type*} [DecidableEq ι] (β : ι → Type*) (i₀ : ι)
    (x : β i₀) (g : ∀ j : {j : ι // j ≠ i₀}, β j.1) : splitPiEquiv β i₀ (x, g) i₀ = x := by
  change (if h : i₀ = i₀ then cast (congrArg β h.symm) x else g ⟨i₀, h⟩) = x
  split_ifs with h <;> [rfl; exact (h rfl).elim]

/-- Evaluation of `splitPiEquiv β i₀ (x, g)` at `j ≠ i₀`. -/
lemma splitPiEquiv_ne {ι : Type*} [DecidableEq ι] (β : ι → Type*) (i₀ : ι)
    (x : β i₀) (g : ∀ j : {j : ι // j ≠ i₀}, β j.1) {j : ι} (hj : j ≠ i₀) :
    splitPiEquiv β i₀ (x, g) j = g ⟨j, hj⟩ := by
  change (if h : j = i₀ then cast (congrArg β h.symm) x else g ⟨j, h⟩) = g ⟨j, hj⟩
  split_ifs with h <;> [exact (hj h).elim; rfl]

/-- Marginalize coordinates `i ≠ i₀` of a product measure on `ι → β` against `F (f i₀)`. -/
lemma split_pi_point_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β]
    (q : ι → β → ℝ) (i₀ : ι) (hq : ∀ i, i ≠ i₀ → IsProbDist (q i)) (F : β → ℝ) :
    (∑ f : ι → β, (∏ i, q i (f i)) * F (f i₀)) = ∑ x : β, q i₀ x * F x := by
  let e := splitPiEquiv (fun _ : ι ↦ β) i₀
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : ∀ g : (∀ j : {j : ι // j ≠ i₀}, β),
      (∏ i : ι, q i (e (x, g) i)) = q i₀ x * ∏ j : {j : ι // j ≠ i₀}, q j.1 (g j) := fun g ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      splitPiEquiv_self, prod_erase_eq_subtype]
    exact congrArg (q i₀ x * ·)
      (Finset.prod_congr rfl fun j _ ↦ by rw [splitPiEquiv_ne _ _ _ _ j.2])
  dsimp only [e] at hprod ⊢; simp_rw [hprod, splitPiEquiv_self, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, (isProbDist_pi fun (j : {j : ι // j ≠ i₀}) ↦ hq j.1 j.2).sum_eq_one,
    one_mul]

/-- Collapse a uniform-plus-equality-indicator sum over `∀ i, ULift (γ i)` onto `target`. -/
lemma sum_pi_unif_indEq {ι : Type u} [Fintype ι] [DecidableEq ι] {γ : ι → Type v}
    [∀ i, Fintype (γ i)] (target : ∀ i, γ i) (F : (∀ i, ULift.{u} (γ i)) → ℝ) :
    (∑ z : (∀ i, ULift.{u} (γ i)),
      (∏ i, unifDist (ULift.{u} (γ i)) (z i)) * (∏ i, indEq (target i) (z i).down) * F z) =
      (∏ i, (Fintype.card (ULift.{u} (γ i)) : ℝ)⁻¹) * F (fun i ↦ ULift.up (target i)) := by
  classical
  let z₀ : ∀ i, ULift.{u} (γ i) := fun i ↦ ULift.up (target i)
  rw [Finset.sum_eq_single z₀]
  · simp_rw [unifDist_apply, z₀, indEq_self, Finset.prod_const_one, mul_one]
  · intro z _ hne
    have hex : ∃ i, (z i).down ≠ target i := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ ULift.ext (hall i))
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (f := fun j ↦ indEq (target j) (z j).down)
      (Finset.mem_univ i) (indEq_of_ne hi.symm), mul_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ z₀)).elim

/-- Factor a sum over `∀ m : M, A m × B₀` where only `(y m₀).2` enters `F`. -/
lemma sum_pi_prod_aux {M : Type*} [Fintype M] [DecidableEq M] {A : M → Type*} [∀ m, Fintype (A m)]
    {B₀ : Type*} [Fintype B₀] [Nonempty B₀] (m₀ : M)
    (pA : ∀ m, A m → ℝ) (pB : B₀ → ℝ) (F : (∀ m, A m) → B₀ → ℝ) :
    (∑ y : (∀ m, A m × B₀),
      (∏ m, (pA m (y m).1 * if m = m₀ then pB (y m).2 else unifDist B₀ (y m).2)) *
        F (fun m ↦ (y m).1) (y m₀).2) =
      ∑ xA : (∀ m, A m), ∑ b : B₀, (∏ m, pA m (xA m)) * pB b * F xA b := by
  let e : ((∀ m, A m) × (M → B₀)) ≃ (∀ m, A m × B₀) :=
    { toFun := fun p m ↦ (p.1 m, p.2 m), invFun := fun y ↦ (fun m ↦ (y m).1, fun m ↦ (y m).2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ (∏ m, (pA m (p.1 m) *
    if m = m₀ then pB (p.2 m) else unifDist B₀ (p.2 m))) * F p.1 (p.2 m₀)) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xA _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum]
  rw [split_pi_point_sum (fun m b ↦ if m = m₀ then pB b else unifDist B₀ b) m₀
    (fun m hm ↦ by simp only [hm, ↓reduceIte]; exact isProbDist_unifDist B₀) (F xA)]
  simp only [↓reduceIte, Finset.mul_sum]

/-! ### Core Observe&Do Equivalence of `toSpecialAt` -/

private lemma not_adj_marg_toSpecialAt {V : Type u} {D : CausalDAG V} {a₀ b₀ : V}
    (u : (toSpecialAt D a₀ b₀).Vertex) (m' : (toSpecialAt D a₀ b₀).M) :
    ¬ (toSpecialAt D a₀ b₀).graph.Adj u (.marg m') := by rcases u with _ | (_ | _) | _ <;> exact id

private lemma not_adj_sel_toSpecialAt {V : Type u} {D : CausalDAG V} {a₀ b₀ : V}
    (s' : (toSpecialAt D a₀ b₀).S) (w : (toSpecialAt D a₀ b₀).Vertex) :
    ¬ (toSpecialAt D a₀ b₀).graph.Adj (.sel s') w := by rcases w with _ | _ | (_ | _) <;> exact id

private lemma dominates_toSpecialAt_fwd {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) (a₀ b₀ : V) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoDominates D (toSpecialAt D a₀ b₀) α := by
  classical
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  refine obsAndDoDominates_of_forall_param fun P hne ↦ ?_
  have hneVis : ∀ a : V, Nonempty (α a) := nonempty_vis_of_smiPairs_nonempty hne
  let _ : Nonempty (ULift.{u} (α a₀)) := ⟨ULift.up (hneVis a₀).some⟩
  let inlM (m : D.M) : (toSpecialAt D a₀ b₀).M := .inl m
  let inrM (u : PUnit) : (toSpecialAt D a₀ b₀).M := .inr u
  let inlS (s : D.S) : (toSpecialAt D a₀ b₀).S := .inl s
  let inrS (u : PUnit) : (toSpecialAt D a₀ b₀).S := .inr u
  let emptyPaM : ∀ m : D.M, ∀ u : D.graph.inNeighborSet (.marg m), P.vertexSpace u.1 :=
    fun m u ↦ (hNoInM u.1 m (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  let αM' : (toSpecialAt D a₀ b₀).M → Type (max u v)
    | .inl m => P.αM m | .inr _ => ULift.{u} (α a₀)
  let instFinM' : ∀ m' : (toSpecialAt D a₀ b₀).M, Fintype (αM' m')
    | .inl m => inferInstanceAs (Fintype (P.αM m))
    | .inr _ => inferInstanceAs (Fintype (ULift.{u} (α a₀)))
  let _ : ∀ m' : D.M ⊕ PUnit, Fintype (αM' m') := instFinM'
  let _ : ∀ m' : (toSpecialAt D a₀ b₀).M, Nonempty (αM' m')
    | .inl m => inferInstanceAs (Nonempty (P.αM m))
    | .inr _ => inferInstanceAs (Nonempty (ULift.{u} (α a₀)))
  let αS' : (toSpecialAt D a₀ b₀).S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let zeroS' : ∀ s' : (toSpecialAt D a₀ b₀).S, αS' s' := fun _ ↦ ULift.up 0
  let visF' : ∀ b : V, (∀ u : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.vis b),
        causalSpaceFamily α αM' αS' u.1) → α b := fun b pa' ↦ P.visFun b fun ⟨u, hu⟩ ↦
    match u, hu with
    | .vis a, hu => if hab : a = a₀ ∧ b = b₀ then cast (congrArg (ULift.{u} ∘ α) hab.1.symm)
        (pa' ⟨.marg (inrM PUnit.unit), Digraph.mem_inNeighborSet_iff.mpr hab.2⟩)
      else pa' ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr ⟨Digraph.mem_inNeighborSet_iff.mp hu,
        hab⟩⟩
    | .marg m, hu => pa' ⟨.marg (inlM m),
        Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu)⟩
    | .sel s, hu => (hNoOutS s (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  let margK' : ∀ m' : (toSpecialAt D a₀ b₀).M,
      (∀ u : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.marg m'),
        causalSpaceFamily α αM' αS' u.1) → αM' m' → ℝ
    | .inl m, _, x => P.K (.marg m) (emptyPaM m) x
    | .inr _, _, z => unifDist (ULift.{u} (α a₀)) z
  have hMargK' : ∀ m' pa', IsProbDist (margK' m' pa')
    | .inl m, _ => P.isCPT (.marg m) (emptyPaM m)
    | .inr _, _ => isProbDist_unifDist (ULift.{u} (α a₀))
  let selK' : ∀ s' : (toSpecialAt D a₀ b₀).S,
      (∀ u : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.sel s'),
        causalSpaceFamily α αM' αS' u.1) → αS' s' → ℝ
    | .inl s, pa' => bernoulliULift (P.K (.sel s) (fun ⟨u, hu⟩ ↦ match u, hu with
        | .vis a, hu => pa' ⟨.vis a,
            Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu)⟩
        | .marg m, hu => pa' ⟨.marg (inlM m),
            Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu)⟩
        | .sel s', hu => (hNoOutS s' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim)
        (P.zeroS s))
    | .inr u, pa' => bernoulliULift (indEq
        (pa' ⟨.vis a₀, Digraph.mem_inNeighborSet_iff.mpr rfl⟩).down
        (pa' ⟨.marg (inrM u), Digraph.mem_inNeighborSet_iff.mpr trivial⟩).down)
  have hSelK' : ∀ s' pa', IsProbDist (selK' s' pa')
    | .inl s, _ => isProbDist_bernoulliULift
        ((P.isCPT (.sel s) _).nonneg _) ((P.isCPT (.sel s) _).le_one _)
    | .inr _, _ => isProbDist_bernoulliULift (indEq_nonneg _ _) (indEq_le_one _ _)
  let P' : CausalParam (toSpecialAt D a₀ b₀).toCausalGraph α :=
    CausalParam.ofKernels αM' αS' zeroS' visF' margK' selK' hMargK' hSelK'
  let c : ℝ := ∏ _ : PUnit, (Fintype.card (ULift.{u} (α a₀)) : ℝ)⁻¹
  have hcPos : 0 < c := Finset.prod_pos fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' (inv_pos.mpr hcPos) ?_⟩
  intro Q _ xSharp xFlat
  suffices hEq : smiJointWeight P' Q xSharp xFlat = c * smiJointWeight P Q xSharp xFlat by
    rw [hEq, inv_mul_cancel_left₀ hcPos.ne']
  rw [smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
  simp_rw [smiFullJoint_def, Finset.mul_sum]
  let eSumM : (∀ m' : (toSpecialAt D a₀ b₀).M, P'.αM m') ≃
      (∀ m : D.M, P.αM m) × (∀ _ : PUnit, ULift.{u} (α a₀)) := @Equiv.sumPiEquivProdPi D.M PUnit αM'
  rw [← Fintype.sum_equiv eSumM.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xM _ ↦ ?_
  have hterm : ∀ z : (∀ _ : PUnit, ULift.{u} (α a₀)),
      Q xSharp * (∏ w : (toSpecialAt D a₀ b₀).Vertex,
        P'.K w (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1)
          (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS w)) =
      (∏ p : PUnit, unifDist (ULift.{u} (α a₀)) (z p)) *
        (∏ p : PUnit, indEq (xSharp a₀) (z p).down) *
        (Q xSharp * ((∏ b : V, indEq (xFlat b)
            (visF' b (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1))) *
          (∏ m : D.M, P.K (.marg m) (emptyPaM m) (xM m)) *
          (∏ s : D.S, selK' (inlS s)
            (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1) (ULift.up 0)))) := by
    intro z
    have hinrMS : ∀ p : PUnit, P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS (.marg (inrM p)) =
        z p := fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
    let prodM (f : (toSpecialAt D a₀ b₀).M → ℝ) : ℝ := ∏ m' : (toSpecialAt D a₀ b₀).M, f m'
    have hPM : ∀ f, prodM f = (∏ m : D.M, f (.inl m)) * (∏ p : PUnit, f (.inr p)) :=
      fun f ↦ Fintype.prod_sum_type f
    let prodS (f : (toSpecialAt D a₀ b₀).S → ℝ) : ℝ := ∏ s' : (toSpecialAt D a₀ b₀).S, f s'
    have hPS : ∀ f, prodS f = (∏ s : D.S, f (.inl s)) * (∏ p : PUnit, f (.inr p)) :=
      fun f ↦ Fintype.prod_sum_type f
    rw [prod_causalVertex]; change Q xSharp * (_ * prodM _ * prodS _) = _; rw [hPM, hPS]
    have hMinl : (∏ m : D.M, P'.K (.marg (.inl m))
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1)
          (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS (.marg (.inl m)))) =
        ∏ m : D.M, P.K (.marg m) (emptyPaM m) (xM m) := Finset.prod_congr rfl fun m _ ↦ by
      change P'.K (.marg (inlM m)) _ (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS _) = _
      rw [CausalParam.mkAssign_marg]; dsimp only [P']; rw [CausalParam.ofKernelsK_marg]; rfl
    have hMinr : (∏ p : PUnit, P'.K (.marg (.inr p))
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1)
          (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS (.marg (.inr p)))) =
        ∏ p : PUnit, unifDist (ULift.{u} (α a₀)) (z p) := Finset.prod_congr rfl fun p _ ↦ by
      change P'.K (.marg (inrM p)) _ (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS _) = _
      rw [CausalParam.mkAssign_marg]; dsimp only [P']; rw [CausalParam.ofKernelsK_marg]; rfl
    have hSinl : (∏ s : D.S, P'.K (.sel (.inl s))
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1)
          (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS (.sel (.inl s)))) =
        ∏ s : D.S, selK' (inlS s)
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1) (ULift.up 0) :=
      Finset.prod_congr rfl fun s _ ↦ by
        change P'.K (.sel (inlS s)) _ (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS _) = _
        rw [CausalParam.mkAssign_sel]; dsimp only [P', zeroS']; rw [CausalParam.ofKernelsK_sel]
    have hSinr : (∏ p : PUnit, P'.K (.sel (.inr p))
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (xM, z)) P'.zeroS u.1)
          (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS (.sel (.inr p)))) =
        ∏ p : PUnit, indEq (xSharp a₀) (z p).down := Finset.prod_congr rfl fun p _ ↦ by
      change P'.K (.sel (inrS p)) _ (P'.mkAssign xFlat (eSumM.symm (xM, z)) P'.zeroS _) = _
      rw [CausalParam.mkAssign_sel]; dsimp only [P', zeroS']; rw [CausalParam.ofKernelsK_sel]
      dsimp only [selK', inrS]; rw [CausalParam.mkAssign_vis, hinrMS, bernoulliULift_zero]
    rw [hMinl, hMinr, hSinl, hSinr]
    dsimp only [P']; simp_rw [CausalParam.ofKernelsK_vis, CausalParam.mkAssign_vis]; ring
  simp_rw [hterm]; rw [sum_pi_unif_indEq (fun _ : PUnit ↦ xSharp a₀)]; congr 1; congr 1
  let z₀ : ∀ _ : PUnit, ULift.{u} (α a₀) := fun _ ↦ ULift.up (xSharp a₀)
  have hinl₀ : ∀ m : D.M, P'.mkAssign xSharp (eSumM.symm (xM, z₀)) P'.zeroS (.marg (inlM m)) =
      xM m := fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
  have hinr₀ : ∀ p : PUnit, P'.mkAssign xSharp (eSumM.symm (xM, z₀)) P'.zeroS (.marg (inrM p)) =
      z₀ p := fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
  rw [prod_causalVertex]; refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [CausalParam.mkAssign_vis, P.K_vis_apply]; congr 1; dsimp only [visF']; congr 1
    funext ⟨u, hu⟩; cases u with
    | vis _ => dsimp only; split_ifs with hab <;> [exact (by
        rcases hab with ⟨rfl, rfl⟩; rw [hinr₀, CausalParam.mkAssign_vis]; rfl);
      rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]]
    | marg m => dsimp only; rw [hinl₀ m, CausalParam.mkAssign_marg]
    | sel s => exact (hNoOutS s (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  · refine Finset.prod_congr rfl fun m _ ↦ ?_; rw [CausalParam.mkAssign_marg]; congr 1
    exact funext fun u ↦ (hNoInM u.1 m (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only [selK', inlS]; rw [bernoulliULift_zero, CausalParam.mkAssign_sel]; congr 1
    funext ⟨u, hu⟩; cases u with
    | vis _ => dsimp only; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
    | marg m => dsimp only; rw [hinl₀ m, CausalParam.mkAssign_marg]
    | sel s' => exact (hNoOutS s' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim

private lemma dominates_toSpecialAt_bwd {V : Type u} [Fintype V] {D : CausalDAG V}
    {a₀ b₀ : V} (hab₀ : D.graph.Adj (.vis a₀) (.vis b₀))
    (hs₀ : ∃ s₀ : D.S, D.graph.Adj (.vis a₀) (.sel s₀))
    (hm₀ : ∃ m₀ : D.M, D.graph.Adj (.marg m₀) (.vis b₀))
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoDominates (toSpecialAt D a₀ b₀) D α := by
  classical
  obtain ⟨s₀, hs₀_adj⟩ := hs₀; obtain ⟨m₀, hm₀_adj⟩ := hm₀
  refine obsAndDoDominates_of_forall_param fun P' _ ↦ ?_
  let _ : ∀ m' : D.M ⊕ PUnit, Fintype (P'.αM m') := P'.instFintypeαM
  let _ : ∀ m' : D.M ⊕ PUnit, Nonempty (P'.αM m') := P'.instNonemptyαM
  let _ : ∀ s' : D.S ⊕ PUnit, Fintype (P'.αS s') := P'.instFintypeαS
  let inlM (m : D.M) : (toSpecialAt D a₀ b₀).M := .inl m
  let inrM : (toSpecialAt D a₀ b₀).M := .inr PUnit.unit
  let inlS (s : D.S) : (toSpecialAt D a₀ b₀).S := .inl s
  let inrS : (toSpecialAt D a₀ b₀).S := .inr PUnit.unit
  let emptyPaM : ∀ m' : (toSpecialAt D a₀ b₀).M,
      ∀ u : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.marg m'), P'.vertexSpace u.1 :=
    fun m' u ↦ (not_adj_marg_toSpecialAt u.1 m' (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  let paSinr (val_a : α a₀) (xm : P'.αM inrM) :
      ∀ u' : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.sel inrS), P'.vertexSpace u'.1 :=
    fun ⟨u', hu'⟩ ↦ match u', hu' with
      | .vis a, hu' => cast (congrArg (ULift.{u} ∘ α)
          (Digraph.mem_inNeighborSet_iff.mp hu' : a = a₀).symm) (ULift.up val_a)
      | .marg (.inl _), hu' => False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
      | .marg (.inr PUnit.unit), _ => xm
      | .sel s', hu' =>
          (not_adj_sel_toSpecialAt s' (.sel inrS) (Digraph.mem_inNeighborSet_iff.mp hu')).elim
  let wSpec (val_a : α a₀) (xm : P'.αM inrM) : ℝ :=
    P'.K (.marg inrM) (emptyPaM inrM) xm * P'.K (.sel inrS) (paSinr val_a xm) (P'.zeroS inrS)
  have hwSpec_nn : ∀ val_a xm, 0 ≤ wSpec val_a xm := fun val_a xm ↦
    mul_nonneg ((P'.isCPT (.marg inrM) (emptyPaM inrM)).nonneg xm)
      ((P'.isCPT (.sel inrS) (paSinr val_a xm)).nonneg (P'.zeroS inrS))
  let gSpec (val_a : α a₀) : ℝ := ∑ xm : P'.αM inrM, wSpec val_a xm
  have hg0 : ∀ val_a, 0 ≤ gSpec val_a := fun a ↦ Finset.sum_nonneg fun xm _ ↦ hwSpec_nn a xm
  have hg1 : ∀ val_a, gSpec val_a ≤ 1 := fun val_a ↦
    (Finset.sum_le_sum fun xm _ ↦ mul_le_of_le_one_right
      ((P'.isCPT (.marg inrM) (emptyPaM inrM)).nonneg xm)
      ((P'.isCPT (.sel inrS) (paSinr val_a xm)).le_one (P'.zeroS inrS))).trans
      (P'.isCPT (.marg inrM) (emptyPaM inrM)).sum_eq_one.le
  let qSpec (val_a : α a₀) : P'.αM inrM → ℝ := posteriorDist (wSpec val_a)
  have hqSpec : ∀ val_a, IsProbDist (qSpec val_a) := fun a ↦ isProbDist_posteriorDist (hwSpec_nn a)
  let αM : D.M → Type (max u v) := fun m ↦ P'.αM (inlM m) × (α a₀ → P'.αM inrM)
  let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let zeroS : ∀ s : D.S, αS s := fun _ ↦ ULift.up 0
  let visF : ∀ b : V, (∀ u : D.graph.inNeighborSet (.vis b),
        causalSpaceFamily α αM αS u.1) → α b := fun b pa ↦ P'.visFun b fun ⟨u', hu'⟩ ↦
    match u', hu' with
    | .vis a, hu' =>
      pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu').1⟩
    | .marg (.inl m), hu' =>
      (pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu')⟩).1
    | .marg (.inr PUnit.unit), hu' => have hb : b = b₀ := Digraph.mem_inNeighborSet_iff.mp hu'
      (pa ⟨.marg m₀, Digraph.mem_inNeighborSet_iff.mpr (hb ▸ hm₀_adj)⟩).2
        (pa ⟨.vis a₀, Digraph.mem_inNeighborSet_iff.mpr (hb ▸ hab₀)⟩).down
    | .sel s', hu' =>
        (not_adj_sel_toSpecialAt s' (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu')).elim
  let margK : ∀ m : D.M, (∀ u : D.graph.inNeighborSet (.marg m),
        causalSpaceFamily α αM αS u.1) → αM m → ℝ := fun m _ y ↦
    P'.K (.marg (inlM m)) (emptyPaM (inlM m)) y.1 * if m = m₀ then
      ∏ val_a : α a₀, qSpec val_a (y.2 val_a) else unifDist (α a₀ → P'.αM inrM) y.2
  have hMargK : ∀ m pa, IsProbDist (margK m pa) := fun m _ ↦ by
    dsimp only [margK, αM]
    refine isProbDist_prod (p₁ := P'.K (.marg (inlM m)) (emptyPaM (inlM m)))
      (p₂ := fun b ↦ if m = m₀ then ∏ val_a : α a₀, qSpec val_a (b val_a)
        else unifDist (α a₀ → P'.αM inrM) b)
      (P'.isCPT (.marg (inlM m)) (emptyPaM (inlM m))) ?_
    by_cases hm : m = m₀ <;> simp only [hm, ↓reduceIte]
    · exact isProbDist_pi (ι := α a₀) hqSpec
    · exact isProbDist_unifDist (α a₀ → P'.αM inrM)
  let paInlMap (s : D.S)
      (pa : ∀ u : D.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) :
      ∀ u' : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.sel (inlS s)), P'.vertexSpace u'.1 :=
    fun ⟨u', hu'⟩ ↦ match u', hu' with
      | .vis a, hu' =>
        pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu')⟩
      | .marg (.inl m), hu' =>
        (pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu')⟩).1
      | .marg (.inr _), hu' => False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
      | .sel s', hu' =>
        (not_adj_sel_toSpecialAt s' (.sel (inlS s)) (Digraph.mem_inNeighborSet_iff.mp hu')).elim
  let selK : ∀ s : D.S, (∀ u : D.graph.inNeighborSet (.sel s),
        causalSpaceFamily α αM αS u.1) → αS s → ℝ :=
    fun s pa ↦ if hs : s = s₀ then
      bernoulliULift (P'.K (.sel (inlS s)) (paInlMap s pa) (P'.zeroS (inlS s)) *
        gSpec (pa ⟨.vis a₀, Digraph.mem_inNeighborSet_iff.mpr (hs.symm ▸ hs₀_adj)⟩).down)
    else bernoulliULift (P'.K (.sel (inlS s)) (paInlMap s pa) (P'.zeroS (inlS s)))
  have hSelK : ∀ s pa, IsProbDist (selK s pa) := fun s _ ↦ by
    dsimp only [selK, αS]; split_ifs
    · exact isProbDist_bernoulli_mul ((P'.isCPT (.sel (inlS s)) _).nonneg _)
        ((P'.isCPT (.sel (inlS s)) _).le_one _) (hg0 _) (hg1 _)
    · exact isProbDist_bernoulliULift ((P'.isCPT (.sel (inlS s)) _).nonneg _)
        ((P'.isCPT (.sel (inlS s)) _).le_one _)
  let P : CausalParam D.toCausalGraph α :=
    CausalParam.ofKernels αM αS zeroS visF margK selK hMargK hSelK
  refine ⟨P, smiPairs_eq_of_smiJointWeight_smul P' P zero_lt_one ?_⟩
  intro Q _ xSharp xFlat
  rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
  simp_rw [smiFullJoint_def]; symm
  let eSum' : (∀ m' : (toSpecialAt D a₀ b₀).M, P'.αM m') ≃
      (∀ m : D.M, P'.αM (inlM m)) × P'.αM inrM :=
    (@Equiv.sumPiEquivProdPi D.M PUnit P'.αM).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.punitArrowEquiv (P'.αM inrM)))
  let restD' (xA : ∀ m : D.M, P'.αM (inlM m)) (xm : P'.αM inrM) : ℝ := Q xSharp *
    ((∏ b : V, P'.K (.vis b) (fun u' ↦ P'.mkAssign xSharp (eSum'.symm (xA, xm)) P'.zeroS u'.1)
        (ULift.up (xFlat b))) *
      (∏ s : D.S, P'.K (.sel (inlS s))
        (fun u' ↦ P'.mkAssign xSharp (eSum'.symm (xA, xm)) P'.zeroS u'.1) (P'.zeroS (inlS s))))
  have hRhsTerm : ∀ y : (∀ m : D.M, αM m),
      Q xSharp * (∏ w : D.Vertex,
        P.K w (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (P.mkAssign xFlat y P.zeroS w)) =
      (∏ m : D.M, (P'.K (.marg (inlM m)) (emptyPaM (inlM m)) (y m).1 *
          if m = m₀ then ∏ val_a : α a₀, qSpec val_a ((y m).2 val_a)
          else unifDist (α a₀ → P'.αM inrM) (y m).2)) *
        (gSpec (xSharp a₀) * restD' (fun m ↦ (y m).1) ((y m₀).2 (xSharp a₀))) := by
    intro y
    let xM'y : ∀ m' : (toSpecialAt D a₀ b₀).M, P'.αM m' :=
      eSum'.symm (fun m ↦ (y m).1, (y m₀).2 (xSharp a₀))
    have hinl : ∀ m : D.M, P'.mkAssign xSharp xM'y P'.zeroS (.marg (inlM m)) = (y m).1 :=
      fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
    have hinr : P'.mkAssign xSharp xM'y P'.zeroS (.marg inrM) = (y m₀).2 (xSharp a₀) := by
      rw [CausalParam.mkAssign_marg]; rfl
    have hPaInl : ∀ s : D.S, paInlMap s (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) =
        fun u' : (toSpecialAt D a₀ b₀).graph.inNeighborSet (.sel (inlS s)) ↦
          P'.mkAssign xSharp xM'y P'.zeroS u'.1 := fun s ↦ by
      funext ⟨u', hu'⟩; rcases u' with _ | (m | _) | s'
      · dsimp only [paInlMap]; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      · dsimp only [paInlMap]; rw [CausalParam.mkAssign_marg]; exact (hinl m).symm
      · exact False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
      · exact (not_adj_sel_toSpecialAt s' _ (Digraph.mem_inNeighborSet_iff.mp hu')).elim
    rw [prod_causalVertex]; dsimp only [P, zeroS]
    simp only [CausalParam.ofKernelsK_vis, CausalParam.ofKernelsK_marg,
      CausalParam.ofKernelsK_sel, CausalParam.mkAssign_vis, CausalParam.mkAssign_marg,
      CausalParam.mkAssign_sel]
    have hVis : (∏ b : V, indEq (xFlat b) (visF b (fun u ↦ P.mkAssign xSharp y P.zeroS u.1))) =
        ∏ b : V, P'.K (.vis b) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
          (ULift.up (xFlat b)) := Finset.prod_congr rfl fun b _ ↦ by
      rw [P'.K_vis_apply]; dsimp only [visF]; congr 2; funext ⟨u', hu'⟩
      rcases u' with _ | (m | ⟨⟩) | s'
      · dsimp only; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      · dsimp only; rw [CausalParam.mkAssign_marg]; exact (hinl m).symm
      · dsimp only; rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_vis]; exact hinr.symm
      · exact (not_adj_sel_toSpecialAt s' _ (Digraph.mem_inNeighborSet_iff.mp hu')).elim
    have hSel : (∏ s : D.S, selK s (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (ULift.up 0)) =
        (∏ s : D.S, P'.K (.sel (inlS s)) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (inlS s))) * gSpec (xSharp a₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ (fun s : D.S ↦ P'.K (.sel (inlS s))
          (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1) (P'.zeroS (inlS s)))
          (Finset.mem_univ s₀)]
      have hAtS₀ : selK s₀ (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (ULift.up 0) =
          P'.K (.sel (inlS s₀)) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (inlS s₀)) * gSpec (xSharp a₀) := by
        dsimp only [selK]; split_ifs with hs <;> [skip; exact (hs rfl).elim]
        rw [bernoulliULift_zero, CausalParam.mkAssign_vis, hPaInl s₀]
      have hOtherS : (∏ s ∈ Finset.univ.erase s₀,
            selK s (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (ULift.up 0)) =
          ∏ s ∈ Finset.univ.erase s₀, P'.K (.sel (inlS s))
            (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1) (P'.zeroS (inlS s)) :=
        Finset.prod_congr rfl fun s hs ↦ by
          have hne_s : s ≠ s₀ := (Finset.mem_erase.mp hs).1
          dsimp only [selK]; split_ifs with hs' <;> [exact (hne_s hs').elim; skip]
          rw [bernoulliULift_zero, hPaInl s]
      rw [hAtS₀, hOtherS]; ring
    rw [hVis, hSel]; dsimp only [margK, restD', xM'y]; ring
  simp_rw [hRhsTerm]
  rw [sum_pi_prod_aux (A := fun m ↦ P'.αM (inlM m)) (B₀ := α a₀ → P'.αM inrM) m₀
    (fun m x ↦ P'.K (.marg (inlM m)) (emptyPaM (inlM m)) x)
    (fun f ↦ ∏ val_a : α a₀, qSpec val_a (f val_a))
    (fun xA f ↦ gSpec (xSharp a₀) * restD' xA (f (xSharp a₀)))]
  have hCollapseF : ∀ xA : (∀ m : D.M, P'.αM (inlM m)),
      (∑ f : α a₀ → P'.αM inrM, (∏ m, P'.K (.marg (inlM m)) (emptyPaM (inlM m)) (xA m)) *
        (∏ val_a, qSpec val_a (f val_a)) * (gSpec (xSharp a₀) * restD' xA (f (xSharp a₀)))) =
      ∑ xm : P'.αM inrM, (∏ m, P'.K (.marg (inlM m)) (emptyPaM (inlM m)) (xA m)) *
        wSpec (xSharp a₀) xm * restD' xA xm := fun xA ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [split_pi_point_sum qSpec (xSharp a₀) (fun y _ ↦ hqSpec y)
      (fun xm ↦ gSpec (xSharp a₀) * restD' xA xm)]
    simp_rw [show ∀ xm, qSpec (xSharp a₀) xm * (gSpec (xSharp a₀) * restD' xA xm) =
      (qSpec (xSharp a₀) xm * gSpec (xSharp a₀)) * restD' xA xm from fun _ ↦ by ring]
    rw [sum_posteriorDist_mul (hwSpec_nn (xSharp a₀)), Finset.mul_sum]
  simp_rw [hCollapseF]; symm
  rw [← Fintype.sum_equiv eSum'.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xA _ ↦ Finset.sum_congr rfl fun xm _ ↦ ?_
  let xM' := eSum'.symm (xA, xm); dsimp only [restD', wSpec]
  let prodM (f : (toSpecialAt D a₀ b₀).M → ℝ) : ℝ := ∏ m' : (toSpecialAt D a₀ b₀).M, f m'
  have hPM : ∀ f, prodM f = (∏ m : D.M, f (.inl m)) * (∏ p : PUnit, f (.inr p)) :=
    fun f ↦ Fintype.prod_sum_type f
  let prodS (f : (toSpecialAt D a₀ b₀).S → ℝ) : ℝ := ∏ s' : (toSpecialAt D a₀ b₀).S, f s'
  have hPS : ∀ f, prodS f = (∏ s : D.S, f (.inl s)) * (∏ p : PUnit, f (.inr p)) :=
    fun f ↦ Fintype.prod_sum_type f
  rw [prod_causalVertex]; change Q xSharp * (_ * prodM _ * prodS _) = _
  rw [hPM, hPS, Fintype.prod_unique (ι := PUnit), Fintype.prod_unique (ι := PUnit)]
  have hMinl : (∏ m : D.M, P'.K (.marg (.inl m)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.marg (.inl m)))) =
      ∏ m : D.M, P'.K (.marg (inlM m)) (emptyPaM (inlM m)) (xA m) :=
    Finset.prod_congr rfl fun m _ ↦ by
      change P'.K (.marg (inlM m)) _ (P'.mkAssign xFlat xM' P'.zeroS (.marg (inlM m))) = _
      rw [CausalParam.mkAssign_marg]; congr 1
      exact funext fun u ↦ (not_adj_marg_toSpecialAt u.1 _
        (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  have hMinr : P'.K (.marg (.inr default)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.marg (.inr default))) =
      P'.K (.marg inrM) (emptyPaM inrM) xm := by
    change P'.K (.marg inrM) _ (P'.mkAssign xFlat xM' P'.zeroS (.marg inrM)) = _
    rw [CausalParam.mkAssign_marg]; congr 1
    exact funext fun u ↦ (not_adj_marg_toSpecialAt u.1 _
      (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  have hSinr : P'.K (.sel (.inr default)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.sel (.inr default))) =
      P'.K (.sel inrS) (paSinr (xSharp a₀) xm) (P'.zeroS inrS) := by
    change P'.K (.sel inrS) _ (P'.mkAssign xFlat xM' P'.zeroS (.sel inrS)) = _
    rw [CausalParam.mkAssign_sel]; congr 1; funext ⟨u', hu'⟩; rcases u' with a | (_ | ⟨⟩) | s'
    · cases (Digraph.mem_inNeighborSet_iff.mp hu' : a = a₀)
      dsimp only [paSinr]; rw [CausalParam.mkAssign_vis]; rfl
    · exact False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
    · change P'.mkAssign xSharp xM' P'.zeroS (.marg inrM) = xm; rw [CausalParam.mkAssign_marg]; rfl
    · exact (not_adj_sel_toSpecialAt s' _ (Digraph.mem_inNeighborSet_iff.mp hu')).elim
  have hSinl : (∏ s : D.S, P'.K (.sel (.inl s)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.sel (.inl s)))) =
      ∏ s : D.S, P'.K (.sel (inlS s))
        (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1) (P'.zeroS (inlS s)) :=
    Finset.prod_congr rfl fun s _ ↦ by
      change P'.K (.sel (inlS s)) _ (P'.mkAssign xFlat xM' P'.zeroS (.sel (inlS s))) = _
      rw [CausalParam.mkAssign_sel]
  have hVisEq : (∏ a : V, P'.K (.vis a) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.vis a))) =
      ∏ b : V, P'.K (.vis b) (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1)
        (ULift.up (xFlat b)) := Finset.prod_congr rfl fun b _ ↦ by rw [CausalParam.mkAssign_vis]
  rw [hMinl, hMinr, hSinl, hSinr, hVisEq]; ring

/-- Core Observe&Do equivalence for replacing a single visible edge `a₀ → b₀` by a special edge
(`lemma_interchangeedges`). -/
theorem obsAndDoEquiv_toSpecialAt_core {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) {a₀ b₀ : V} (hab₀ : D.graph.Adj (.vis a₀) (.vis b₀))
    (hs₀ : ∃ s₀ : D.S, D.graph.Adj (.vis a₀) (.sel s₀))
    (hm₀ : ∃ m₀ : D.M, D.graph.Adj (.marg m₀) (.vis b₀))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (toSpecialAt D a₀ b₀) α :=
  obsAndDoEquiv_iff.mpr (Set.Subset.antisymm
    (obsAndDoDominates_iff.mp (dominates_toSpecialAt_fwd hET a₀ b₀ α))
    (obsAndDoDominates_iff.mp (dominates_toSpecialAt_bwd hab₀ hs₀ hm₀ α)))

/-! ### Global `toSpecial` Equivalence and Stage-4 (`IsToSpecial`) Invariant -/

private noncomputable def toSpecialFinset {V : Type u} (D : CausalDAG V)
    (F : Finset D.toCausalGraph.ConvEdge) : CausalDAG V :=
  let EF := {e : D.toCausalGraph.ConvEdge // e ∈ F}
  let g : Digraph (CausalVertex V (D.M ⊕ EF) (D.S ⊕ EF)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b) ∧
            ¬ ∃ he : D.toCausalGraph.IsConvertibleVisEdge a b,
              (⟨(a, b), he⟩ : D.toCausalGraph.ConvEdge) ∈ F
        | .vis a, .sel (.inl s) => D.graph.Adj (.vis a) (.sel s)
        | .marg (.inl m), .vis b => D.graph.Adj (.marg m) (.vis b)
        | .marg (.inl m), .sel (.inl s) => D.graph.Adj (.marg m) (.sel s)
        | .vis a, .sel (.inr e) => a = e.1.1.1
        | .marg (.inr e), .sel (.inr e') => e = e'
        | .marg (.inr e), .vis b => b = e.1.1.2
        | _, _ => False }
  { M := D.M ⊕ EF, S := D.S ⊕ EF, graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id)
      (fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id)
      D.visDigraph_isAcyclic (fun _ _ h ↦ h.1) }

private noncomputable def nonVisIso_toSpecialFinset_empty {V : Type u} {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) :
    (toSpecialFinset D ∅).toCausalGraph.NonVisIso D.toCausalGraph := by
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  let EF := {e : D.toCausalGraph.ConvEdge // e ∈ (∅ : Finset D.toCausalGraph.ConvEdge)}
  have _ : IsEmpty EF := ⟨fun e ↦ Finset.notMem_empty _ e.2⟩
  refine { equivM := Equiv.sumEmpty D.M EF, equivS := Equiv.sumEmpty D.S EF, adj_iff := ?_ }
  rintro (a | (m | e) | (s | e)) w
  · rcases w with b | (m' | e') | (s' | e') <;>
      first | exact isEmptyElim e' | exact ⟨fun h ↦ (hNoInM _ m' h).elim, False.elim⟩ |
        exact ⟨fun h ↦ ⟨h, fun ⟨_, hp⟩ ↦ Finset.notMem_empty _ hp⟩, fun h ↦ h.1⟩ | rfl
  · rcases w with b | (m' | e') | (s' | e') <;>
      first | exact isEmptyElim e' | exact ⟨fun h ↦ (hNoInM _ m' h).elim, False.elim⟩ | rfl
  · exact isEmptyElim e
  · exact ⟨fun h ↦ (hNoOutS s _ h).elim, False.elim⟩
  · exact isEmptyElim e

private noncomputable def nonVisIso_toSpecialFinset_univ {V : Type u} [Fintype V]
    (D : CausalDAG V)
    [DecidablePred (fun e : V × V ↦ D.toCausalGraph.IsConvertibleVisEdge e.1 e.2)] :
    (toSpecialFinset D Finset.univ).toCausalGraph.NonVisIso (toSpecial D).toCausalGraph := by
  let eSub : {e : D.toCausalGraph.ConvEdge // e ∈ Finset.univ} ≃ D.toCausalGraph.ConvEdge :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  refine { equivM := Equiv.sumCongr (Equiv.refl D.M) eSub
           equivS := Equiv.sumCongr (Equiv.refl D.S) eSub, adj_iff := ?_ }
  rintro (a | (m | e) | s) w
  · rcases w with b | _ | (s' | e') <;> first | rfl | exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨h1, fun ⟨he, _⟩ ↦ h2 he⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun he ↦ h2 ⟨he, Finset.mem_univ _⟩⟩⟩
  · rcases w with _ | _ | (_ | _) <;> exact Iff.rfl
  · rcases w with _ | _ | (_ | _) <;> first | rfl | exact eSub.apply_eq_iff_eq
  · exact Iff.rfl

private noncomputable def nonVisIso_toSpecialFinset_insert {V : Type u} (D : CausalDAG V)
    [DecidableEq D.toCausalGraph.ConvEdge] {F : Finset D.toCausalGraph.ConvEdge}
    {e₀ : D.toCausalGraph.ConvEdge} (he₀ : e₀ ∉ F) :
    (toSpecialAt (toSpecialFinset D F) e₀.1.1 e₀.1.2).toCausalGraph.NonVisIso
      (toSpecialFinset D (insert e₀ F)).toCausalGraph := by
  let EF := {e : D.toCausalGraph.ConvEdge // e ∈ F}
  let EIns := {e : D.toCausalGraph.ConvEdge // e ∈ insert e₀ F}
  let eEF : EF ⊕ PUnit ≃ EIns :=
    { toFun := fun | .inl ⟨e, he⟩ => ⟨e, Finset.mem_insert_of_mem he⟩
                   | .inr _ => ⟨e₀, Finset.mem_insert_self e₀ F⟩
      invFun := fun ⟨e, he⟩ ↦
        if h : e = e₀ then .inr PUnit.unit else .inl ⟨e, Finset.mem_of_mem_insert_of_ne he h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨e, he⟩ | ⟨⟩
        · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
          dsimp only; split_ifs with h <;> [exact (hne h).elim; rfl]
        · dsimp only; split_ifs with h <;> [rfl; exact (h rfl).elim]
      right_inv := fun ⟨e, he⟩ ↦ by dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl }
  refine { equivM := (Equiv.sumAssoc D.M EF PUnit).trans (Equiv.sumCongr (Equiv.refl D.M) eEF)
           equivS := (Equiv.sumAssoc D.S EF PUnit).trans (Equiv.sumCongr (Equiv.refl D.S) eEF)
           adj_iff := ?_ }
  rintro (a | ((m | e) | ⟨⟩) | (s | e) | ⟨⟩) w
  · rcases w with b | _ | ((s | e) | ⟨⟩) <;> try rfl
    change (D.graph.Adj (.vis a) (.vis b) ∧ ¬ ∃ he : D.toCausalGraph.IsConvertibleVisEdge a b,
        (⟨(a, b), he⟩ : D.toCausalGraph.ConvEdge) ∈ insert e₀ F) ↔
      (D.graph.Adj (.vis a) (.vis b) ∧ ¬ ∃ he : D.toCausalGraph.IsConvertibleVisEdge a b,
        (⟨(a, b), he⟩ : D.toCausalGraph.ConvEdge) ∈ F) ∧ ¬ (a = e₀.1.1 ∧ b = e₀.1.2)
    simp only [Finset.mem_insert]
    refine ⟨fun ⟨h1, hn⟩ ↦ ⟨⟨h1, fun ⟨he, hm⟩ ↦ hn ⟨he, Or.inr hm⟩⟩, fun ⟨ha, hb⟩ ↦
        hn ⟨ha.symm ▸ hb.symm ▸ e₀.2, Or.inl (Subtype.ext (Prod.ext ha hb))⟩⟩,
      fun ⟨⟨h1, hn⟩, hne⟩ ↦ ⟨h1, fun ⟨he, hc⟩ ↦ hc.elim
        (fun heq ↦ hne ⟨congrArg (·.1.1) heq, congrArg (·.1.2) heq⟩) (fun hm ↦ hn ⟨he, hm⟩)⟩⟩
  · rcases w with _ | _ | ((_ | _) | ⟨⟩) <;> exact Iff.rfl
  · rcases w with _ | _ | ((_ | e') | ⟨⟩) <;> first | exact Iff.rfl |
      exact ⟨fun h ↦ Sum.inl.inj (eEF.injective h), fun h ↦ by cases h; rfl⟩ |
      exact ⟨fun h ↦ (by have h' := eEF.injective h; cases h'), False.elim⟩
  · rcases w with _ | _ | ((_ | e') | ⟨⟩) <;> first | exact Iff.rfl |
      exact ⟨fun h ↦ (by have h' := eEF.injective h; cases h'), False.elim⟩ |
      exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

/-- Global `ToSpecial` preserves Observe&Do equivalence on any Stage-3 (`IsSplit`) DAG
(`lemma_interchangeedges`). -/
theorem obsAndDoEquiv_toSpecial {V : Type u} [Fintype V] {D : CausalDAG V}
    (hSp : D.toCausalGraph.IsSplit) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (toSpecial D) α := by
  classical
  have hFin : ∀ F : Finset D.toCausalGraph.ConvEdge, ObsAndDoEquiv D (toSpecialFinset D F) α := by
    intro F; induction F using Finset.induction_on with
    | empty => exact obsAndDoEquiv_of_nonVisIso (nonVisIso_toSpecialFinset_empty hSp.1.1).symm α
    | @insert e₀ F he₀ ih =>
      have hET_F : (toSpecialFinset D F).toCausalGraph.IsExogTerm :=
        (CausalGraph.isExogTerm_def _).mpr ⟨fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id,
          fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id⟩
      have hadj : (toSpecialFinset D F).graph.Adj (.vis e₀.1.1) (.vis e₀.1.2) :=
        ⟨e₀.2.1, fun ⟨_, hmem⟩ ↦ he₀ (by convert hmem)⟩
      obtain ⟨s₀, hs₀⟩ := e₀.2.2.1; obtain ⟨m₀, hm₀⟩ := e₀.2.2.2
      have hStep := obsAndDoEquiv_toSpecialAt_core (D := toSpecialFinset D F) hET_F hadj
        ⟨.inl s₀, hs₀⟩ ⟨.inl m₀, hm₀⟩ α
      have hIso := obsAndDoEquiv_of_nonVisIso (nonVisIso_toSpecialFinset_insert D he₀) α
      rw [obsAndDoEquiv_iff] at ih hStep hIso ⊢; exact ih.trans (hStep.trans hIso)
  have hUniv := hFin Finset.univ
  have hIsoU := obsAndDoEquiv_of_nonVisIso (nonVisIso_toSpecialFinset_univ D) α
  rw [obsAndDoEquiv_iff] at hUniv hIsoU ⊢; exact hUniv.trans hIsoU

/-- Applying `toSpecial` to a Stage-3 (`IsSplit`) DAG establishes the Stage-4 (`IsToSpecial`)
invariant (`lemma_interchangeedges`). -/
theorem isToSpecial_toSpecial {V : Type u} [Fintype V] {D : CausalDAG V}
    (hSp : D.toCausalGraph.IsSplit) : (toSpecial D).toCausalGraph.IsToSpecial := by
  have hET : (toSpecial D).toCausalGraph.IsExogTerm := (CausalGraph.isExogTerm_def _).mpr
    ⟨fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id,
     fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id⟩
  have hadj : ∀ (m : (toSpecial D).M) (s : (toSpecial D).S),
      (toSpecial D).graph.Adj (.marg m) (.sel s) →
        (∃ m₀ s₀, m = .inl m₀ ∧ s = .inl s₀ ∧ D.graph.Adj (.marg m₀) (.sel s₀)) ∨
          (∃ e, m = .inr e ∧ s = .inr e) := by
    rintro (m | e) (s | e') h
    · exact Or.inl ⟨m, s, rfl, rfl, h⟩
    · exact False.elim h
    · exact False.elim h
    · exact Or.inr ⟨e, rfl, congrArg Sum.inr (Eq.symm h)⟩
  refine ⟨⟨⟨hET, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro m₁ m₂ ⟨s₀, h₁, h₂⟩
    have ha₁ := hadj m₁ s₀ h₁; have ha₂ := hadj m₂ s₀ h₂
    rcases ha₁ with ⟨m₁', s', rfl, rfl, hm₁⟩ | ⟨e₁, rfl, rfl⟩ <;>
      rcases ha₂ with ⟨m₂', s'', rfl, hs', hm₂⟩ | ⟨e₂, rfl, he₂⟩
    · cases hs'; exact congrArg Sum.inl (hSp.1.2.1 m₁' m₂' ⟨s', hm₁, hm₂⟩)
    · cases he₂
    · cases hs'
    · cases he₂; rfl
  · rintro s₁ s₂ ⟨m₀, h₁, h₂⟩
    have ha₁ := hadj m₀ s₁ h₁; have ha₂ := hadj m₀ s₂ h₂
    rcases ha₁ with ⟨m', s₁', rfl, rfl, hs₁⟩ | ⟨e₁, rfl, rfl⟩ <;>
      rcases ha₂ with ⟨m'', s₂', hm', rfl, hs₂⟩ | ⟨e₂, he₂, rfl⟩
    · cases hm'; exact congrArg Sum.inl (hSp.1.2.2 s₁' s₂' ⟨m', hs₁, hs₂⟩)
    · cases he₂
    · cases hm'
    · cases he₂; rfl
  · rintro (m | e) (s | e') h
    · obtain ⟨_, ⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ := hSp.2 m s h
      refine ⟨h, ⟨a, CausalGraph.mem_visParentsSel_iff.mpr
          ((CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mp ha),
        fun y hy ↦ hua y ((CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mpr
          ((CausalGraph.mem_visParentsSel_iff (G := (toSpecial D).toCausalGraph)).mp hy))⟩,
        ⟨b, CausalGraph.mem_visChildrenMarg_iff.mpr
          ((CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mp hb),
        fun y hy ↦ hub y ((CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mpr
          ((CausalGraph.mem_visChildrenMarg_iff (G := (toSpecial D).toCausalGraph)).mp hy))⟩⟩
    · exact False.elim h
    · exact False.elim h
    · subst h; exact ⟨rfl, ⟨e.1.1, CausalGraph.mem_visParentsSel_iff.mpr rfl,
          fun _ hy ↦ CausalGraph.mem_visParentsSel_iff.mp hy⟩,
        ⟨e.1.2, CausalGraph.mem_visChildrenMarg_iff.mpr rfl,
          fun _ hy ↦ CausalGraph.mem_visChildrenMarg_iff.mp hy⟩⟩
  · rintro a b ⟨⟨h1, hnot⟩, ⟨s | e₁, hs⟩, ⟨m | e₂, hm⟩⟩ <;> exact hnot ⟨h1, by
      first | exact ⟨s, hs⟩ | exact hs ▸ e₁.2.2.1, by first | exact ⟨m, hm⟩ | exact hm ▸ e₂.2.2.2⟩

end Papers.arxiv_2509_20433
