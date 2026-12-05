module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Bunkova, "Polynomial vector fields
   in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus",
   arXiv:2512.14605, https://arxiv.org/abs/2512.14605. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Direct-Limit Space $\mathbb{C}^\infty$ and Polynomial Vector Fields

This module formalizes the infinite-dimensional complex space
$\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$ equipped with the direct limit
topology, continuous polynomial evaluation, and continuous polynomial vector fields induced by
stage-preserving derivations on $\mathbb{C}[b_{i,2j-1}]$.

## Main declarations

* `Papers.arxiv_2512_14605.C3`: the finite-dimensional stage $\mathbb{C}^{3g}$ modeled as
  `Fin g → Fin 3 → ℂ`.
* `Papers.arxiv_2512_14605.transitionMap`, `Papers.arxiv_2512_14605.continuous_transitionMap`:
  zero-padding linear inclusions $\mathbb{C}^{3g} \hookrightarrow \mathbb{C}^{3h}$ for $g \le h$
  and their continuity.
* `Papers.arxiv_2512_14605.CInf`, `Papers.arxiv_2512_14605.CInf.coord`: the direct-limit
  vector space $\mathbb{C}^\infty = \bigoplus_{n \in \mathbb{N}} \mathbb{C}^3$ with its
  `AddCommGroup`, `Module ℂ`, direct-limit `TopologicalSpace`, and `T2Space` instances.
* `Papers.arxiv_2512_14605.stageIncl`, `Papers.arxiv_2512_14605.stageTrunc`,
  `Papers.arxiv_2512_14605.continuous_iff_continuous_comp_stageIncl`,
  `Papers.arxiv_2512_14605.isClosedEmbedding_stageIncl`: canonical stage inclusions and
  truncation projections, universal property of the direct limit topology, and closed embeddings
  of finite stages.
* `Papers.arxiv_2512_14605.evalCInf`, `Papers.arxiv_2512_14605.continuous_evalCInf`,
  `Papers.arxiv_2512_14605.evalC3`, `Papers.arxiv_2512_14605.continuous_evalC3`: continuous
  evaluation of multivariate polynomials on $\mathbb{C}^\infty$ and $\mathbb{C}^{3g}$.
* `Papers.arxiv_2512_14605.vectorFieldStage`, `Papers.arxiv_2512_14605.vectorField`,
  `Papers.arxiv_2512_14605.vectorField_stageIncl`,
  `Papers.arxiv_2512_14605.continuous_vectorField`,
  `Papers.arxiv_2512_14605.hasDerivAt_evalCInf_vectorField`: stage-restricted and global
  polynomial vector fields associated with a stage-preserving derivation, their continuity in
  the direct limit topology, and directional differentiation of polynomial functions along the
  vector field.

## Source correspondence

* `PolyVecFields.tex` (`arXiv:2512.14605`, Section 1):
  definition of $\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$ with the direct limit
  topology induced from the finite-dimensional spaces $\mathbb{C}^{3g}$, and polynomial vector
  fields on $\mathbb{C}^\infty$ determined by derivations tangent to every finite stage.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_14605

open Topology

/-! ### Finite stages $\mathbb{C}^{3g}$ and transition maps -/

/-- The finite-dimensional complex space $\mathbb{C}^{3g}$ at stage $g$, indexed by
$(j, i) \in \mathrm{Fin}\,g \times \mathrm{Fin}\,3$ corresponding to coordinates
$(b_{1,2j-1}, b_{2,2j-1}, b_{3,2j-1})_{j=1}^g$. -/
abbrev C3 (g : ℕ) := Fin g → Fin 3 → ℂ

/-- Zero-padding linear inclusion $\mathbb{C}^{3g} \hookrightarrow \mathbb{C}^{3h}$ for
$g \le h$. -/
noncomputable def transitionMap {g h : ℕ} (hgh : g ≤ h) : C3 g →ₗ[ℂ] C3 h where
  toFun x j := Fin.append x (0 : C3 (h - g)) (j.cast (Nat.add_sub_of_le hgh).symm)
  map_add' x y := by
    ext j i
    change Fin.append (x + y) 0 (j.cast (Nat.add_sub_of_le hgh).symm) i =
      Fin.append x 0 (j.cast (Nat.add_sub_of_le hgh).symm) i +
        Fin.append y 0 (j.cast (Nat.add_sub_of_le hgh).symm) i
    by_cases hj : j.1 < g
    · have hcast : j.cast (Nat.add_sub_of_le hgh).symm = Fin.castAdd (h - g) ⟨j.1, hj⟩ :=
        Fin.ext rfl
      rw [hcast, Fin.append_left, Fin.append_left, Fin.append_left]
      rfl
    · have hcast : j.cast (Nat.add_sub_of_le hgh).symm =
          Fin.natAdd g ⟨j.1 - g, Nat.sub_lt_sub_right (le_of_not_gt hj) j.2⟩ :=
        Fin.ext (Nat.add_sub_cancel' (le_of_not_gt hj)).symm
      rw [hcast, Fin.append_right, Fin.append_right, Fin.append_right]
      simp
  map_smul' c x := by
    ext j i
    change Fin.append (c • x) 0 (j.cast (Nat.add_sub_of_le hgh).symm) i =
      c * Fin.append x 0 (j.cast (Nat.add_sub_of_le hgh).symm) i
    by_cases hj : j.1 < g
    · have hcast : j.cast (Nat.add_sub_of_le hgh).symm = Fin.castAdd (h - g) ⟨j.1, hj⟩ :=
        Fin.ext rfl
      rw [hcast, Fin.append_left, Fin.append_left]
      rfl
    · have hcast : j.cast (Nat.add_sub_of_le hgh).symm =
          Fin.natAdd g ⟨j.1 - g, Nat.sub_lt_sub_right (le_of_not_gt hj) j.2⟩ :=
        Fin.ext (Nat.add_sub_cancel' (le_of_not_gt hj)).symm
      rw [hcast, Fin.append_right, Fin.append_right]
      simp

@[simp, grind =]
theorem transitionMap_apply {g h : ℕ} (hgh : g ≤ h) (x : C3 g) (j : Fin h) :
    transitionMap hgh x j = if hj : j.1 < g then x ⟨j.1, hj⟩ else 0 := by
  by_cases hj : j.1 < g
  · have hcast : j.cast (Nat.add_sub_of_le hgh).symm = Fin.castAdd (h - g) ⟨j.1, hj⟩ :=
      Fin.ext rfl
    rw [transitionMap, LinearMap.coe_mk, AddHom.coe_mk, hcast, Fin.append_left, dite_eq_left hj]
  · have hcast : j.cast (Nat.add_sub_of_le hgh).symm =
        Fin.natAdd g ⟨j.1 - g, Nat.sub_lt_sub_right (le_of_not_gt hj) j.2⟩ :=
      Fin.ext (Nat.add_sub_cancel' (le_of_not_gt hj)).symm
    rw [transitionMap, LinearMap.coe_mk, AddHom.coe_mk, hcast, Fin.append_right,
      dite_eq_right hj]
    rfl

/-- The transition map at the same stage is the identity. -/
@[simp]
theorem transitionMap_self (g : ℕ) : transitionMap (le_refl g) = LinearMap.id := by
  ext x j i
  simp

/-- Composition of transition maps across stages $g \le h \le k$. -/
theorem transitionMap_comp {g h k : ℕ} (hgh : g ≤ h) (hhk : h ≤ k) :
    (transitionMap hhk).comp (transitionMap hgh) = transitionMap (hgh.trans hhk) := by
  ext x j i
  simp only [LinearMap.comp_apply, transitionMap_apply]
  split_ifs with hjk hjg hjg
  · simp
  · simp
  · exact absurd (lt_of_lt_of_le hjg hgh) hjk
  · rfl

/-- Each zero-padding transition map $\mathbb{C}^{3g} \hookrightarrow \mathbb{C}^{3h}$ is
continuous. -/
theorem continuous_transitionMap {g h : ℕ} (hgh : g ≤ h) : Continuous (transitionMap hgh) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j.1 < g
  · simpa [hj] using continuous_apply (⟨j.1, hj⟩ : Fin g)
  · simpa [hj] using continuous_const

/-! ### Direct-limit space $\mathbb{C}^\infty$ and direct limit topology -/

/-- The infinite-dimensional complex vector space
$\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$, represented as the algebraic direct
sum $\bigoplus_{n \in \mathbb{N}} \mathbb{C}^3$. -/
@[ext]
structure CInf where
  /-- Underlying finitely supported sequence of triples in $\mathbb{C}^3$. -/
  val : DirectSum ℕ (fun _ ↦ Fin 3 → ℂ)

/-- Coordinate accessor `b.coord i n` giving the $(i, n)$-th coordinate $b_{i+1, 2n+1}$ of
`b : CInf`. -/
def CInf.coord (b : CInf) (i : Fin 3) (n : ℕ) : ℂ :=
  b.val n i

theorem CInf.ext_coord {x y : CInf} (h : ∀ i n, x.coord i n = y.coord i n) : x = y := by
  ext n i
  exact h i n

noncomputable instance instAddCommGroupCInf : AddCommGroup CInf where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := CInf.ext (add_assoc x.val y.val z.val)
  zero_add x := CInf.ext (zero_add x.val)
  add_zero x := CInf.ext (add_zero x.val)
  nsmul_zero x := CInf.ext (zero_smul ℕ x.val)
  nsmul_succ n x := CInf.ext (succ_nsmul x.val n)
  zsmul_zero' x := CInf.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := CInf.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := CInf.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := CInf.ext (neg_add_cancel x.val)
  add_comm x y := CInf.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := CInf.ext (sub_eq_add_neg x.val y.val)

noncomputable instance instModuleCInf : Module ℂ CInf where
  smul c x := ⟨c • x.val⟩
  one_smul x := CInf.ext (one_smul ℂ x.val)
  mul_smul a b x := CInf.ext (mul_smul a b x.val)
  smul_zero a := CInf.ext (smul_zero a)
  smul_add a x y := CInf.ext (smul_add a x.val y.val)
  add_smul a b x := CInf.ext (add_smul a b x.val)
  zero_smul x := CInf.ext (zero_smul ℂ x.val)

@[simp, grind =]
theorem coord_zero (i : Fin 3) (n : ℕ) : (0 : CInf).coord i n = 0 :=
  rfl

@[simp, grind =]
theorem coord_add (x y : CInf) (i : Fin 3) (n : ℕ) :
    (x + y).coord i n = x.coord i n + y.coord i n :=
  rfl

@[simp, grind =]
theorem coord_neg (x : CInf) (i : Fin 3) (n : ℕ) : (-x).coord i n = -x.coord i n :=
  rfl

@[simp, grind =]
theorem coord_sub (x y : CInf) (i : Fin 3) (n : ℕ) :
    (x - y).coord i n = x.coord i n - y.coord i n :=
  rfl

@[simp, grind =]
theorem coord_smul (c : ℂ) (x : CInf) (i : Fin 3) (n : ℕ) :
    (c • x).coord i n = c * x.coord i n :=
  rfl

/-- Canonical linear inclusion $\mathbb{C}^{3g} \hookrightarrow \mathbb{C}^\infty$ of stage
$g$ into the direct limit. -/
noncomputable def stageIncl (g : ℕ) : C3 g →ₗ[ℂ] CInf where
  toFun x := ⟨∑ j : Fin g, DirectSum.lof ℂ ℕ (fun _ ↦ Fin 3 → ℂ) j.1 (x j)⟩
  map_add' x y := by
    apply CInf.ext
    change ∑ j : Fin g, DirectSum.lof ℂ ℕ (fun _ ↦ Fin 3 → ℂ) j.1 (x j + y j) =
      (∑ j : Fin g, DirectSum.lof ℂ ℕ (fun _ ↦ Fin 3 → ℂ) j.1 (x j)) +
        (∑ j : Fin g, DirectSum.lof ℂ ℕ (fun _ ↦ Fin 3 → ℂ) j.1 (y j))
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply CInf.ext
    change ∑ j : Fin g, DirectSum.lof ℂ ℕ (fun _ ↦ Fin 3 → ℂ) j.1 (c • x j) =
      c • ∑ j : Fin g, DirectSum.lof ℂ ℕ (fun _ ↦ Fin 3 → ℂ) j.1 (x j)
    simp only [LinearMap.map_smul, Finset.smul_sum]

@[simp, grind =]
theorem coord_stageIncl (g : ℕ) (x : C3 g) (i : Fin 3) (n : ℕ) :
    (stageIncl g x).coord i n = if hn : n < g then x ⟨n, hn⟩ i else 0 := by
  simp only [CInf.coord, stageIncl, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of]
  rw [DirectSum.sum_apply, Finset.sum_apply]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hj' : j.1 ≠ n := fun h ↦ hj (Fin.ext h)
      rw [DirectSum.of_apply, dite_eq_right hj']
      rfl
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj' : j.1 ≠ n := fun h ↦ hn (h ▸ j.2)
    rw [DirectSum.of_apply, dite_eq_right hj']
    rfl

/-- Compatibility of the canonical inclusions with the transition maps:
`stageIncl h ∘ transitionMap hgh = stageIncl g`. -/
theorem stageIncl_comp_transitionMap {g h : ℕ} (hgh : g ≤ h) :
    stageIncl h ∘ transitionMap hgh = stageIncl g := by
  ext x n i
  change (stageIncl h (transitionMap hgh x)).coord i n = (stageIncl g x).coord i n
  rw [coord_stageIncl, coord_stageIncl]
  split_ifs with hnh hng hng
  · simp [hng]
  · simp [hng]
  · exact absurd (lt_of_lt_of_le hng hgh) hnh
  · rfl

/-- Canonical linear projection $\mathbb{C}^\infty \to \mathbb{C}^{3g}$ truncating to the
first $g$ stages. -/
noncomputable def stageTrunc (g : ℕ) : CInf →ₗ[ℂ] C3 g where
  toFun b j i := b.coord i j.1
  map_add' x y := by ext j i; simp
  map_smul' c x := by ext j i; simp

@[simp, grind =]
theorem stageTrunc_apply (g : ℕ) (b : CInf) (j : Fin g) (i : Fin 3) :
    stageTrunc g b j i = b.coord i j.1 :=
  rfl

/-- Truncating after inclusion recovers the original point in $\mathbb{C}^{3g}$. -/
@[simp, grind =]
theorem stageTrunc_stageIncl (g : ℕ) (x : C3 g) : stageTrunc g (stageIncl g x) = x := by
  ext j i
  simp [j.2]

/-- Direct limit topology on $\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$, defined
as the final (coinduced) topology with respect to all canonical inclusions `stageIncl g`. -/
noncomputable instance instTopologicalSpaceCInf : TopologicalSpace CInf :=
  ⨆ g : ℕ, TopologicalSpace.coinduced (stageIncl g) inferInstance

/-- Universal property of the direct limit topology on $\mathbb{C}^\infty$: a map
`f : CInf → Y` is continuous if and only if its restriction `f ∘ stageIncl g` to every stage
$g$ is continuous. -/
theorem continuous_iff_continuous_comp_stageIncl {Y : Type*} [TopologicalSpace Y]
    (f : CInf → Y) : Continuous f ↔ ∀ g : ℕ, Continuous (f ∘ stageIncl g) := by
  simp only [continuous_def, isOpen_iSup_iff, isOpen_coinduced, Set.preimage_comp]
  exact ⟨fun hf g s hs ↦ hf s hs g, fun hg s hs g ↦ hg g s hs⟩

/-- Each canonical stage inclusion `stageIncl g : C3 g → CInf` is continuous. -/
theorem continuous_stageIncl (g : ℕ) : Continuous (stageIncl g) :=
  (continuous_iff_continuous_comp_stageIncl id).1 continuous_id g

/-- Each canonical stage truncation `stageTrunc g : CInf → C3 g` is continuous. -/
theorem continuous_stageTrunc (g : ℕ) : Continuous (stageTrunc g) := by
  rw [continuous_iff_continuous_comp_stageIncl]
  intro h
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  change Continuous fun x : C3 h ↦ (stageIncl h x).coord i j.1
  simp only [coord_stageIncl]
  by_cases hj : j.1 < h
  · have hfun : (fun x : C3 h ↦ if hj' : j.1 < h then x ⟨j.1, hj'⟩ i else 0) =
        (fun p : Fin 3 → ℂ ↦ p i) ∘ (fun x : C3 h ↦ x ⟨j.1, hj⟩) := by
      ext x
      simp [hj]
    rw [hfun]
    exact (continuous_apply i).comp (continuous_apply (⟨j.1, hj⟩ : Fin h))
  · have hfun : (fun x : C3 h ↦ if hj' : j.1 < h then x ⟨j.1, hj'⟩ i else 0) =
        fun _ ↦ 0 := by
      ext x
      simp [hj]
    rw [hfun]
    exact continuous_const

/-- Each coordinate projection `b ↦ b.coord i n` on $\mathbb{C}^\infty$ is continuous. -/
theorem continuous_coord (i : Fin 3) (n : ℕ) : Continuous (fun b : CInf ↦ b.coord i n) := by
  have h : (fun b : CInf ↦ b.coord i n) =
      fun b : CInf ↦ stageTrunc (n + 1) b ⟨n, Nat.lt_succ_self n⟩ i :=
    rfl
  rw [h]
  exact (continuous_apply i).comp
    ((continuous_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))).comp
      (continuous_stageTrunc (n + 1)))

/-- The direct-limit space $\mathbb{C}^\infty$ is Hausdorff, via the continuous linear
injection into the product space $\mathbb{N} \to \mathbb{C}^3$. -/
instance instT2SpaceCInf : T2Space CInf := by
  have hinj : Function.Injective (fun b : CInf ↦ fun n i ↦ b.coord i n) := by
    intro x y h
    exact CInf.ext_coord fun i n ↦ congrFun (congrFun h n) i
  have hcont : Continuous (fun b : CInf ↦ fun n i ↦ b.coord i n) :=
    continuous_pi fun n ↦ continuous_pi fun i ↦ continuous_coord i n
  exact T2Space.of_injective_continuous hinj hcont

/-- Each canonical inclusion `stageIncl g : C3 g → CInf` is a closed embedding. -/
theorem isClosedEmbedding_stageIncl (g : ℕ) : IsClosedEmbedding (stageIncl g) where
  eq_induced := by
    rw [TopologicalSpace.ext_iff]
    intro U
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨stageTrunc g ⁻¹' U, (continuous_stageTrunc g).isOpen_preimage U hU, ?_⟩,
      fun ⟨V, hV, hVU⟩ ↦ hVU ▸ (continuous_stageIncl g).isOpen_preimage V hV⟩
    ext x
    simp
  injective := fun x y h ↦ by simpa using congrArg (stageTrunc g) h
  isClosed_range := by
    have hrange : Set.range (stageIncl g) = {b : CInf | stageIncl g (stageTrunc g b) = b} := by
      ext b
      refine ⟨?_, fun hb ↦ ⟨stageTrunc g b, hb⟩⟩
      rintro ⟨x, rfl⟩
      change stageIncl g (stageTrunc g (stageIncl g x)) = stageIncl g x
      rw [stageTrunc_stageIncl]
    rw [hrange]
    exact isClosed_eq ((continuous_stageIncl g).comp (continuous_stageTrunc g)) continuous_id

/-! ### Continuous polynomial evaluation -/

/-- Evaluation of multivariate polynomials in $\mathbb{C}[b_{i,2j-1}]$ as complex-valued
functions on $\mathbb{C}^\infty$. -/
noncomputable def evalCInf : MvPolynomial (Fin 3 × ℕ) ℂ →ₐ[ℂ] (CInf → ℂ) where
  toFun p b := MvPolynomial.eval (fun c ↦ b.coord c.1 c.2) p
  map_one' := by ext b; simp
  map_mul' p q := by ext b; simp
  map_zero' := by ext b; simp
  map_add' p q := by ext b; simp
  commutes' c := by ext b; simp

@[simp, grind =]
theorem evalCInf_apply (p : MvPolynomial (Fin 3 × ℕ) ℂ) (b : CInf) :
    evalCInf p b = MvPolynomial.eval (fun c ↦ b.coord c.1 c.2) p :=
  rfl

/-- Evaluating a coordinate variable `MvPolynomial.X (i, n)` on `CInf` extracts coordinate
`(i, n)`. -/
theorem evalCInf_X (i : Fin 3) (n : ℕ) (b : CInf) :
    evalCInf (MvPolynomial.X (i, n)) b = b.coord i n := by
  simp

/-- Every polynomial function `evalCInf p : CInf → ℂ` is continuous in the direct limit
topology. -/
theorem continuous_evalCInf (p : MvPolynomial (Fin 3 × ℕ) ℂ) : Continuous (evalCInf p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : evalCInf (MvPolynomial.C a) = fun _ ↦ a := by ext b; simp
    rw [h]
    exact continuous_const
  | add p q hp hq =>
    have h : evalCInf (p + q) = fun b ↦ evalCInf p b + evalCInf q b := by ext b; simp
    rw [h]
    exact hp.add hq
  | mul_X p c hp =>
    have h : evalCInf (p * MvPolynomial.X c) = fun b ↦ evalCInf p b * b.coord c.1 c.2 := by
      ext b
      simp
    rw [h]
    exact hp.mul (continuous_coord c.1 c.2)

/-- Evaluation of multivariate polynomials on the finite-dimensional stage $\mathbb{C}^{3g}$
obtained by precomposing `evalCInf` with `stageIncl g`. -/
noncomputable def evalC3 (g : ℕ) : MvPolynomial (Fin 3 × ℕ) ℂ →ₐ[ℂ] (C3 g → ℂ) where
  toFun p x := evalCInf p (stageIncl g x)
  map_one' := by ext x; simp
  map_mul' p q := by ext x; simp
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp
  commutes' c := by ext x; simp

@[simp, grind =]
theorem evalC3_apply (g : ℕ) (p : MvPolynomial (Fin 3 × ℕ) ℂ) (x : C3 g) :
    evalC3 g p x = evalCInf p (stageIncl g x) :=
  rfl

/-- Evaluating a coordinate variable `MvPolynomial.X (i, n)` on `C3 g` extracts the `(i, n)`
coordinate of `stageIncl g x`. -/
theorem evalC3_X (g : ℕ) (i : Fin 3) (n : ℕ) (x : C3 g) :
    evalC3 g (MvPolynomial.X (i, n)) x = (stageIncl g x).coord i n := by
  simp

/-- Every polynomial function `evalC3 g p : C3 g → ℂ` is continuous. -/
theorem continuous_evalC3 (g : ℕ) (p : MvPolynomial (Fin 3 × ℕ) ℂ) : Continuous (evalC3 g p) :=
  (continuous_evalCInf p).comp (continuous_stageIncl g)

/-! ### Polynomial vector fields from stage-preserving derivations -/

/-- Stage-$g$ restriction of the polynomial vector field determined by a derivation `D`. -/
noncomputable def vectorFieldStage
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (g : ℕ) (x : C3 g) : C3 g :=
  fun j i ↦ evalC3 g (D (MvPolynomial.X (i, j.1))) x

@[simp, grind =]
theorem vectorFieldStage_apply
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (g : ℕ) (x : C3 g) (j : Fin g) (i : Fin 3) :
    vectorFieldStage D g x j i = evalC3 g (D (MvPolynomial.X (i, j.1))) x :=
  rfl

/-- Global polynomial vector field on $\mathbb{C}^\infty$ determined by a derivation `D`
satisfying the stage-preservation condition `hD`. -/
noncomputable def vectorField
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (hD : ∀ (g : ℕ) (x : C3 g) (i : Fin 3) (m : ℕ),
      g ≤ m → evalC3 g (D (MvPolynomial.X (i, m))) x = 0)
    (b : CInf) : CInf where
  val := by
    classical
    let g : ℕ := b.val.support.sup Nat.succ
    have hg : stageIncl g (stageTrunc g b) = b := by
      ext n i
      change (stageIncl g (stageTrunc g b)).coord i n = b.coord i n
      rw [coord_stageIncl]
      split_ifs with hn
      · simp
      · have hnot : n ∉ b.val.support := fun hmem ↦
          hn (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hmem))
        have hval : b.val n = 0 := DFinsupp.notMem_support_iff.mp hnot
        simp [CInf.coord, hval]
    exact ⟨fun n i ↦ evalCInf (D (MvPolynomial.X (i, n))) b,
      Trunc.mk ⟨(Finset.range g).1, fun n ↦ by
        by_cases hn : n ∈ Finset.range g
        · exact Or.inl hn
        · refine Or.inr (funext fun i ↦ ?_)
          rw [Finset.mem_range, not_lt] at hn
          rw [← hg]
          exact hD g (stageTrunc g b) i n hn⟩⟩

@[simp, grind =]
theorem coord_vectorField
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (hD : ∀ (g : ℕ) (x : C3 g) (i : Fin 3) (m : ℕ),
      g ≤ m → evalC3 g (D (MvPolynomial.X (i, m))) x = 0)
    (b : CInf) (i : Fin 3) (n : ℕ) :
    (vectorField D hD b).coord i n = evalCInf (D (MvPolynomial.X (i, n))) b :=
  rfl

/-- Compatibility of `vectorField D hD` with the canonical stage inclusions `stageIncl g`. -/
theorem vectorField_stageIncl
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (hD : ∀ (g : ℕ) (x : C3 g) (i : Fin 3) (m : ℕ),
      g ≤ m → evalC3 g (D (MvPolynomial.X (i, m))) x = 0)
    (g : ℕ) (x : C3 g) :
    vectorField D hD (stageIncl g x) = stageIncl g (vectorFieldStage D g x) := by
  ext n i
  change (vectorField D hD (stageIncl g x)).coord i n =
    (stageIncl g (vectorFieldStage D g x)).coord i n
  rw [coord_vectorField, coord_stageIncl]
  split_ifs with hn
  · simp
  · exact hD g x i n (le_of_not_gt hn)

/-- The polynomial vector field `vectorField D hD : CInf → CInf` is continuous in the direct
limit topology. -/
theorem continuous_vectorField
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (hD : ∀ (g : ℕ) (x : C3 g) (i : Fin 3) (m : ℕ),
      g ≤ m → evalC3 g (D (MvPolynomial.X (i, m))) x = 0) :
    Continuous (vectorField D hD) := by
  rw [continuous_iff_continuous_comp_stageIncl]
  intro g
  have hcomp : vectorField D hD ∘ stageIncl g = stageIncl g ∘ vectorFieldStage D g := by
    ext x n i
    exact congrArg (fun b : CInf ↦ b.coord i n) (vectorField_stageIncl D hD g x)
  rw [hcomp]
  refine (continuous_stageIncl g).comp (continuous_pi fun j ↦ continuous_pi fun i ↦ ?_)
  exact continuous_evalC3 g (D (MvPolynomial.X (i, j.1)))

/-- Directional derivative of polynomial evaluation along `vectorField D hD`: for every
polynomial $p$ and point $b \in \mathbb{C}^\infty$, the derivative at $t = 0$ of
$t \mapsto p(b + t \cdot V_D(b))$ equals $(Dp)(b)$. -/
theorem hasDerivAt_evalCInf_vectorField
    (D : Derivation ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) (MvPolynomial (Fin 3 × ℕ) ℂ))
    (hD : ∀ (g : ℕ) (x : C3 g) (i : Fin 3) (m : ℕ),
      g ≤ m → evalC3 g (D (MvPolynomial.X (i, m))) x = 0)
    (p : MvPolynomial (Fin 3 × ℕ) ℂ) (b : CInf) :
    HasDerivAt (fun t : ℂ ↦ evalCInf p (b + t • vectorField D hD b))
      (evalCInf (D p) b) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun t : ℂ ↦ evalCInf (MvPolynomial.C a) (b + t • vectorField D hD b)) =
        fun _ ↦ a := by
      ext t
      simp
    have hderiv : evalCInf (D (MvPolynomial.C a)) b = 0 := by
      have hC : MvPolynomial.C a = algebraMap ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) a := rfl
      rw [hC, Derivation.map_algebraMap, map_zero]
      rfl
    rw [hfun, hderiv]
    exact hasDerivAt_const 0 a
  | add p q hp hq =>
    have hfun : (fun t : ℂ ↦ evalCInf (p + q) (b + t • vectorField D hD b)) =
        fun t : ℂ ↦ evalCInf p (b + t • vectorField D hD b) +
          evalCInf q (b + t • vectorField D hD b) := by
      ext t
      simp
    have hderiv : evalCInf (D (p + q)) b = evalCInf (D p) b + evalCInf (D q) b := by
      rw [Derivation.map_add, map_add]
      rfl
    rw [hfun, hderiv]
    exact hp.add hq
  | mul_X p c hp =>
    have hX : HasDerivAt
        (fun t : ℂ ↦ evalCInf (MvPolynomial.X c) (b + t • vectorField D hD b))
        (evalCInf (D (MvPolynomial.X c)) b) 0 := by
      have hfunX : (fun t : ℂ ↦ evalCInf (MvPolynomial.X c) (b + t • vectorField D hD b)) =
          fun t : ℂ ↦ b.coord c.1 c.2 + t * evalCInf (D (MvPolynomial.X c)) b := by
        ext t
        simp [coord_add, coord_smul, coord_vectorField]
      rw [hfunX]
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const
        (evalCInf (D (MvPolynomial.X c)) b)).const_add (b.coord c.1 c.2)
    have hmul := hp.mul hX
    have hderiv : evalCInf (D (p * MvPolynomial.X c)) b =
        evalCInf (D p) b * evalCInf (MvPolynomial.X c) (b + (0 : ℂ) • vectorField D hD b) +
        evalCInf p (b + (0 : ℂ) • vectorField D hD b) *
          evalCInf (D (MvPolynomial.X c)) b := by
      simp only [zero_smul, add_zero, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        Pi.add_apply, Pi.mul_apply]
      ring
    rw [hderiv]
    convert hmul using 1
    ext t
    simp

end Papers.arxiv_2512_14605
