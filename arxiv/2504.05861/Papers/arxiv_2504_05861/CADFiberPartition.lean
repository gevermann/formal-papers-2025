module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2504_05861.PolyPartitionCells
import Papers.arxiv_2504_05861.SimplexEncoding
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Stack.Basic

/-!
# Parameterized CAD Fibers and Universal Lower-Dimensional Cut Complexity

This helper module provides the real-algebraic parameterized CAD engine powering Case I of the
inductive proof of **Corollary 2.3** (`cor:polypartition`, `main.tex:388-395`) in
`PolyPartitionConnected.lean`:

1. **Fiber-CAD Coordinate Embedding** (`isCAD_fiber_openEmbedding`): for any CAD `𝒞` of
   `Fin (M + d) → ℝ` (space coordinates prepended before `M` parameter coordinates) and any cell
   `E ∈ 𝒞`, there exist `e ≤ d` and an injection `ι : Fin e → Fin d` independent of the parameter
   `θ : Fin M → ℝ` such that every nonempty fiber `E_θ ⊆ ℝ^d` is connected and maps via
   `x ↦ x ∘ ι` by an open embedding onto an open connected subset of `ℝ^e`.
2. **Universal Parameterized Cut CAD** (`exists_universal_cut_cad`): uniform finite cell count and
   uniform lower-dimensional description complexity `(s_W, Δ_W)` and `(s_Z, Δ_Z)` for slicing any
   semialgebraic set `U ⊆ ℝ^d` of complexity `(s_U, Δ_U)` by any nonzero polynomial `g` of degree
   `≤ Δ_0`, simultaneously tracking intersections with any polynomial `h` of degree `≤ Δ_0`.
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### 1. Prepending Coordinates and Parameterized CAD Fibers -/

section FiberCAD

/-- Prepend `d` space coordinates `x : Fin d → ℝ` before `M` parameter coordinates
`θ : Fin M → ℝ` into `Fin (M + d) → ℝ`, matching `TauCeti.IsCAD`'s `Fin.cons`/`Fin.tail`
recursion on `M + (d + 1) = (M + d) + 1`. -/
def prependVec {M : ℕ} : ∀ {d : ℕ}, (Fin d → ℝ) → (Fin M → ℝ) → (Fin (M + d) → ℝ)
  | 0, _, θ => θ
  | _ + 1, x, θ => Fin.cons (x 0) (prependVec (Fin.tail x) θ)

/-- Coordinate index bijection corresponding to `prependVec`. -/
def prependIdxEquiv {M : ℕ} : ∀ {d : ℕ}, Fin d ⊕ Fin M ≃ Fin (M + d)
  | 0 => Equiv.emptySum (Fin 0) (Fin M)
  | d + 1 =>
    { toFun := fun s ↦ match s with
        | Sum.inl i => Fin.cases 0 (fun j ↦ (prependIdxEquiv (d := d) (Sum.inl j)).succ) i
        | Sum.inr r => (prependIdxEquiv (d := d) (Sum.inr r)).succ
      invFun := Fin.cases (Sum.inl 0) (fun k ↦ match prependIdxEquiv (d := d).symm k with
        | Sum.inl j => Sum.inl j.succ
        | Sum.inr r => Sum.inr r)
      left_inv := fun s ↦ by
        rcases s with i | r
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp
          · simp [Equiv.symm_apply_apply]
        · simp [Equiv.symm_apply_apply]
      right_inv := fun k ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp
        · dsimp only [Fin.cases_succ]
          generalize h : (prependIdxEquiv (d := d)).symm j = z
          have hj : prependIdxEquiv (d := d) z = j := by rw [← h, Equiv.apply_symm_apply]
          rcases z with a | r <;> simp [hj] }

lemma prependVec_apply_equiv {M : ℕ} :
    ∀ {d : ℕ} (x : Fin d → ℝ) (θ : Fin M → ℝ) (s : Fin d ⊕ Fin M),
      prependVec x θ (prependIdxEquiv s) = Sum.elim x θ s
  | 0, x, θ, s => by
    rcases s with i | r
    · exact Fin.elim0 i
    · rfl
  | d + 1, x, θ, s => by
    rcases s with i | r
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [prependVec, prependIdxEquiv]
      · simp only [prependVec, prependIdxEquiv, Equiv.coe_fn_mk, Fin.cases_succ,
          Fin.cons_succ, Sum.elim_inl]
        have ih := prependVec_apply_equiv (M := M) (d := d) (Fin.tail x) θ (Sum.inl j)
        simpa [Fin.tail] using ih
    · simp only [prependVec, prependIdxEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Sum.elim_inr]
      exact prependVec_apply_equiv (M := M) (d := d) (Fin.tail x) θ (Sum.inr r)

lemma prependVec_eq_comp_symm {M d : ℕ} (x : Fin d → ℝ) (θ : Fin M → ℝ) :
    prependVec x θ = Sum.elim x θ ∘ (prependIdxEquiv (M := M) (d := d)).symm := by
  ext k
  have h := prependVec_apply_equiv x θ ((prependIdxEquiv (M := M) (d := d)).symm k)
  simpa using h

lemma continuous_prependVec_left {M : ℕ} :
    ∀ {d : ℕ} (θ : Fin M → ℝ), Continuous (fun x : Fin d → ℝ ↦ prependVec x θ)
  | 0, _ => continuous_const
  | d + 1, θ => by
    have htail : Continuous (fun x : Fin (d + 1) → ℝ ↦ Fin.tail x) :=
      continuous_pi fun i ↦ continuous_apply i.succ
    have hrec := (continuous_prependVec_left (M := M) (d := d) θ).comp htail
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [prependVec] using continuous_apply (0 : Fin (d + 1))
    · change Continuous (fun x : Fin (d + 1) → ℝ ↦ prependVec (Fin.tail x) θ j)
      exact (continuous_apply j).comp hrec

/-- Fiber of a set `E ⊆ Fin (M + d) → ℝ` over parameter `θ : Fin M → ℝ`. -/
def cadFiber {M d : ℕ} (E : Set (Fin (M + d) → ℝ)) (θ : Fin M → ℝ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | prependVec x θ ∈ E}

/-- **Fiber-CAD Coordinate Embedding**: for any CAD `𝒞` of `Fin (M + d) → ℝ` and any cell `E ∈ 𝒞`,
there exist a fiber dimension `e ≤ d` and an injection `ι : Fin e → Fin d` (depending ONLY on `E`,
independent of `θ`) such that every nonempty fiber `cadFiber E θ` is connected and maps via
`x ↦ x ∘ ι` by an open embedding into `Fin e → ℝ`. -/
theorem isCAD_fiber_openEmbedding {M : ℕ} :
    ∀ {d : ℕ} {𝒞 : Set (Set (Fin (M + d) → ℝ))},
      TauCeti.IsCAD (M + d) 𝒞 →
      ∀ {E : Set (Fin (M + d) → ℝ)}, E ∈ 𝒞 →
        ∃ (e : ℕ) (_ : e ≤ d) (ι : Fin e → Fin d),
          Function.Injective ι ∧
          ∀ θ : Fin M → ℝ, (cadFiber E θ).Nonempty →
            IsConnected (cadFiber E θ) ∧
            Topology.IsOpenEmbedding (fun x : cadFiber E θ ↦ x.1 ∘ ι)
  | 0, 𝒞, _, E, _ => by
    refine ⟨0, le_rfl, Fin.elim0, Function.injective_of_subsingleton _, fun θ hne ↦ ?_⟩
    have huniv : cadFiber E θ = Set.univ := by
      ext x
      obtain ⟨x₀, hx₀⟩ := hne
      have hx : x = x₀ := Subsingleton.elim x x₀
      simpa [hx] using hx₀
    have hconn : IsConnected (cadFiber E θ) := by
      rw [huniv, Set.univ_unique]; exact isConnected_singleton
    refine ⟨hconn, ?_⟩
    have heq : (fun x : cadFiber E θ ↦ x.1 ∘ Fin.elim0) = Subtype.val := by
      ext x i; exact Fin.elim0 i
    rw [heq, huniv]
    exact isOpen_univ.isOpenEmbedding_subtypeVal
  | d + 1, 𝒞, h𝒞, E, hE => by
    cases h𝒞 with
    | succ k θ_fn h𝒟 hθ =>
      obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.mp hE
      obtain ⟨e, he, ι, hι, ih⟩ := isCAD_fiber_openEmbedding h𝒟 hC
      rcases TauCeti.mem_stackCells.mp hEC with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · -- Section over `C`: keep fiber dimension `e ≤ d < d + 1` and shift `ι` by `Fin.succ`.
        refine ⟨e, Nat.le_succ_of_le he, Fin.succ ∘ ι, (Fin.succ_injective d).comp hι,
          fun θ hne ↦ ?_⟩
        have hCne : (cadFiber C θ).Nonempty := by
          obtain ⟨x₀, hx₀⟩ := hne
          exact ⟨Fin.tail x₀, (TauCeti.mem_image_cylinder.mp hx₀).1⟩
        obtain ⟨hCconn, hCemb⟩ := ih θ hCne
        let fC : cadFiber C θ → C := fun y ↦ ⟨prependVec y.1 θ, y.2⟩
        have hfC_cont : Continuous fC :=
          ((continuous_prependVec_left θ).comp continuous_subtype_val).subtype_mk _
        let θ' : Fin (k C) → cadFiber C θ → ℝ := fun r y ↦ θ_fn C r (fC y)
        have hθ'_cont : ∀ r, Continuous (θ' r) := fun r ↦
          ((hθ C hC).continuous r).comp hfC_cont
        have hθ'_mono : ∀ y, StrictMono fun r ↦ θ' r y := fun y ↦ (hθ C hC).strictMono (fC y)
        have hfib_eq : cadFiber (M := M) (d := d + 1)
            (TauCeti.cylinder C '' TauCeti.sectionSet (θ_fn C) i) θ =
            TauCeti.cylinder (cadFiber C θ) '' TauCeti.sectionSet θ' i := by
          ext x
          simp only [cadFiber, Set.mem_ofPred_eq, TauCeti.mem_image_cylinder,
            TauCeti.mem_sectionSet, prependVec, Fin.tail_cons, Fin.cons_zero, θ', fC]
        rw [hfib_eq]
        refine ⟨TauCeti.isConnected_of_mem_stackCells hCconn hθ'_cont hθ'_mono
          (TauCeti.image_cylinder_sectionSet_mem_stackCells i), ?_⟩
        exact hCemb.comp (TauCeti.isOpenEmbedding_tail_image_cylinder_sectionSet i (hθ'_cont i))
      · -- Sector over `C`: increment fiber dimension to `e + 1 ≤ d + 1` and keep coordinate `0`.
        refine ⟨e + 1, Nat.succ_le_succ he, Fin.cons 0 (Fin.succ ∘ ι),
          Fin.cons_injective_iff.mpr ⟨fun ⟨l, hl⟩ ↦ Fin.succ_ne_zero _ hl,
            (Fin.succ_injective d).comp hι⟩, fun θ hne ↦ ?_⟩
        have hCne : (cadFiber C θ).Nonempty := by
          obtain ⟨x₀, hx₀⟩ := hne
          exact ⟨Fin.tail x₀, (TauCeti.mem_image_cylinder.mp hx₀).1⟩
        obtain ⟨hCconn, hCemb⟩ := ih θ hCne
        let fC : cadFiber C θ → C := fun y ↦ ⟨prependVec y.1 θ, y.2⟩
        have hfC_cont : Continuous fC :=
          ((continuous_prependVec_left θ).comp continuous_subtype_val).subtype_mk _
        let θ' : Fin (k C) → cadFiber C θ → ℝ := fun r y ↦ θ_fn C r (fC y)
        have hθ'_cont : ∀ r, Continuous (θ' r) := fun r ↦
          ((hθ C hC).continuous r).comp hfC_cont
        have hθ'_mono : ∀ y, StrictMono fun r ↦ θ' r y := fun y ↦ (hθ C hC).strictMono (fC y)
        have hfib_eq : cadFiber (M := M) (d := d + 1)
            (TauCeti.cylinder C '' TauCeti.sectorSet (θ_fn C) j) θ =
            TauCeti.cylinder (cadFiber C θ) '' TauCeti.sectorSet θ' j := by
          ext x
          simp only [cadFiber, Set.mem_ofPred_eq, TauCeti.mem_image_cylinder,
            TauCeti.mem_sectorSet, prependVec, Fin.tail_cons, Fin.cons_zero, θ', fC]
        rw [hfib_eq]
        refine ⟨TauCeti.isConnected_of_mem_stackCells hCconn hθ'_cont hθ'_mono
          (TauCeti.image_cylinder_sectorSet_mem_stackCells j), ?_⟩
        convert TauCeti.isOpenEmbedding_cons_image_cylinder_sectorSet hCemb hθ'_cont j using 1
        funext y l
        cases l using Fin.cases <;> simp [Fin.tail]

/-- A nonzero polynomial in `ℝ[x_1, …, x_d]` cannot vanish on any nonempty open subset of `ℝ^d`. -/
lemma not_subset_polyZeroSet_of_isOpen {d : ℕ} {g : MvPolynomial (Fin d) ℝ} (hg : g ≠ 0)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ¬ (U ⊆ polyZeroSet g) := by
  intro hsub
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let L : ℕ := g.totalDegree + 1
  let tbl : Fin d → Fin L → ℝ :=
    fun j a ↦ x₀ j + (r / 2) * ((a.1 : ℝ) / (L : ℝ))
  have htbl_inj : ∀ j : Fin d, Function.Injective (tbl j) := by
    intro j a b hab
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have heq : (a.1 : ℝ) = (b.1 : ℝ) := by
      have h1 : (r / 2) * ((a.1 : ℝ) / (L : ℝ)) = (r / 2) * ((b.1 : ℝ) / (L : ℝ)) := by
        dsimp only [tbl] at hab; linarith
      have h2 := mul_left_cancel₀ (show r / 2 ≠ 0 by positivity) h1
      exact (div_left_inj₀ hLpos.ne').mp h2
    exact Fin.ext (Nat.cast_injective heq)
  have hall_zero : ∀ a : Fin d → Fin L, MvPolynomial.eval (fun j ↦ tbl j (a j)) g = 0 := by
    intro a
    refine hsub (hball ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    rw [Real.dist_eq]
    dsimp only [tbl]
    have ha_lt : (a j).1 < L := (a j).2
    have hdiv_nn : 0 ≤ ((a j).1 : ℝ) / (L : ℝ) := by positivity
    have hdiv_lt : ((a j).1 : ℝ) / (L : ℝ) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < (L : ℝ))).mpr (by exact_mod_cast ha_lt)
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by positivity) hdiv_nn)]
    nlinarith
  have hcard_eq : ((Finset.univ : Finset (Fin d → Fin L)).filter fun a ↦
      MvPolynomial.eval (fun j ↦ tbl j (a j)) g = 0).card = L ^ d := by
    rw [Finset.filter_true_of_mem (fun a _ ↦ hall_zero a), Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hSZ := card_eval_eq_zero_productGrid_le tbl htbl_inj g hg
  rw [hcard_eq] at hSZ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hg0 : g.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ ↦ by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp)
    rw [hg0, pow_zero, zero_mul] at hSZ; omega
  · have hpow : L ^ d = L * L ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    rw [hpow] at hSZ
    have hpos : 0 < L ^ (d - 1) := pow_pos (by omega) _
    have hle : L ≤ g.totalDegree := Nat.le_of_mul_le_mul_right hSZ hpos
    dsimp only [L] at hle; omega

/-- If a nonempty CAD fiber `cadFiber E θ ⊆ polyZeroSet g` for a nonzero `g`, then its fiber
dimension `e` is strictly less than `d`. -/
lemma fiber_dim_lt_of_subset_polyZeroSet {d e : ℕ} (he : e ≤ d) {ι : Fin e → Fin d}
    (hι : Function.Injective ι) {E_θ : Set (Fin d → ℝ)} (hne : E_θ.Nonempty)
    (hemb : Topology.IsOpenEmbedding (fun x : E_θ ↦ x.1 ∘ ι))
    {g : MvPolynomial (Fin d) ℝ} (hg : g ≠ 0) (hsub : E_θ ⊆ polyZeroSet g) : e < d := by
  by_contra hge
  have hed : e = d := le_antisymm he (Nat.le_of_not_lt hge)
  subst hed
  have hbij : Function.Bijective ι := Finite.injective_iff_bijective.mp hι
  let eqv : Fin e ≃ Fin e := Equiv.ofBijective ι hbij
  let hom : (Fin e → ℝ) ≃ₜ (Fin e → ℝ) :=
    { toFun := fun x ↦ x ∘ eqv.symm
      invFun := fun x ↦ x ∘ ι
      left_inv := fun x ↦ by ext j; exact congrArg x (eqv.symm_apply_apply j)
      right_inv := fun x ↦ by ext j; exact congrArg x (eqv.apply_symm_apply j)
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (eqv.symm i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (ι i) }
  have hhom_apply : ∀ x : Fin e → ℝ, hom.symm x = x ∘ ι := fun _ ↦ rfl
  have hopen_img : IsOpen (Set.range fun x : E_θ ↦ x.1 ∘ ι) := hemb.isOpen_range
  have hpre : E_θ = hom.symm ⁻¹' (Set.range fun x : E_θ ↦ x.1 ∘ ι) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_range, Subtype.exists, hhom_apply]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have heq : y = x := by
        ext j
        have h1 := congrFun hyx (eqv.symm j)
        have h2 : ι (eqv.symm j) = j := eqv.apply_symm_apply j
        simpa [h2] using h1
      rwa [← heq]
  have hopen_E : IsOpen E_θ := by
    rw [hpre]; exact hopen_img.preimage hom.symm.continuous
  exact not_subset_polyZeroSet_of_isOpen hg hopen_E hne hsub

end FiberCAD

/-! ### 2. Monomial Indexing and Universal Parameterized Cut CAD -/

section UniversalCutCAD

/-- Explicit `Finset` of all exponent multi-indices `α : Fin d →₀ ℕ` of degree `≤ Δ`. -/
noncomputable def monomFinset (d Δ : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin (Δ + 1))).image
    (fun a ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (a j).1)).filter fun α ↦ α.degree ≤ Δ

lemma mem_monomFinset_iff {d Δ : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ monomFinset d Δ ↔ α.degree ≤ Δ := by
  simp only [monomFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hdeg
  have hle : ∀ j : Fin d, α j ≤ Δ := fun j ↦ by
    calc α j ≤ ∑ i : Fin d, α i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ = α.degree := (Finsupp.degree_eq_sum α).symm
      _ ≤ Δ := hdeg
  refine ⟨fun j ↦ ⟨α j, Nat.lt_succ_of_le (hle j)⟩, ?_⟩
  ext j; simp

/-- Number of monomials in `d` variables of total degree `≤ Δ`. -/
noncomputable def numMonoms (d Δ : ℕ) : ℕ := (monomFinset d Δ).card

/-- Bijection between `Fin (numMonoms d Δ)` and monomials of degree `≤ Δ`. -/
noncomputable def monomOf (d Δ : ℕ) (i : Fin (numMonoms d Δ)) : Fin d →₀ ℕ :=
  ((monomFinset d Δ).equivFin.symm i).1

lemma monomOf_injective (d Δ : ℕ) : Function.Injective (monomOf d Δ) := fun _ _ h ↦
  (monomFinset d Δ).equivFin.symm.injective (Subtype.ext h)

lemma monomOf_degree_le (d Δ : ℕ) (i : Fin (numMonoms d Δ)) :
    (monomOf d Δ i).degree ≤ Δ :=
  mem_monomFinset_iff.mp ((monomFinset d Δ).equivFin.symm i).2

lemma exists_monomOf_eq {d Δ : ℕ} {α : Fin d →₀ ℕ} (hα : α.degree ≤ Δ) :
    ∃ i : Fin (numMonoms d Δ), monomOf d Δ i = α := by
  let s : monomFinset d Δ := ⟨α, mem_monomFinset_iff.mpr hα⟩
  refine ⟨(monomFinset d Δ).equivFin s, ?_⟩
  simp [monomOf, s]

/-- Polynomial in `Fin d` variables determined by its coefficients on `Fin (numMonoms d Δ)`. -/
noncomputable def polyOfCoeffs (d Δ : ℕ) (c : Fin (numMonoms d Δ) → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin (numMonoms d Δ), MvPolynomial.monomial (monomOf d Δ i) (c i)

lemma coeff_polyOfCoeffs (d Δ : ℕ) (c : Fin (numMonoms d Δ) → ℝ) (i : Fin (numMonoms d Δ)) :
    (polyOfCoeffs d Δ c).coeff (monomOf d Δ i) = c i := by
  rw [polyOfCoeffs, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp [MvPolynomial.coeff_monomial]
  · intro j _ hji
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hEq
    · exact (hji (monomOf_injective d Δ hEq)).elim
    · rfl
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma polyOfCoeffs_totalDegree_le (d Δ : ℕ) (c : Fin (numMonoms d Δ) → ℝ) :
    (polyOfCoeffs d Δ c).totalDegree ≤ Δ := by
  refine Finset.sup_le fun α hα ↦ ?_
  rw [polyOfCoeffs, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hα
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [MvPolynomial.coeff_monomial] at hi
  split_ifs at hi with hEq
  · rw [← hEq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finsupp.degree_eq_sum]
    exact monomOf_degree_le d Δ i
  · exact (hi rfl).elim

/-- Coefficient vector recovering any `p : MvPolynomial (Fin d) ℝ` of degree `≤ Δ`. -/
noncomputable def coeffsOfPoly (d Δ : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    Fin (numMonoms d Δ) → ℝ :=
  fun i ↦ p.coeff (monomOf d Δ i)

lemma polyOfCoeffs_coeffsOfPoly {d Δ : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ Δ) :
    polyOfCoeffs d Δ (coeffsOfPoly d Δ p) = p := by
  ext α
  by_cases hα : α.degree ≤ Δ
  · obtain ⟨i, rfl⟩ := exists_monomOf_eq hα
    rw [coeff_polyOfCoeffs, coeffsOfPoly]
  · have h0_p : p.coeff α = 0 := by
      by_contra hne
      have hle : α.degree ≤ p.totalDegree := by
        rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)]
        exact Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e)
          (MvPolynomial.mem_support_iff.mpr hne)
      exact hα (hle.trans hp)
    have h0_l : (polyOfCoeffs d Δ (coeffsOfPoly d Δ p)).coeff α = 0 := by
      rw [polyOfCoeffs, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · exact (hα (hEq ▸ monomOf_degree_le d Δ i)).elim
      · rfl
    rw [h0_l, h0_p]

lemma coeffsOfPoly_ne_zero {d Δ : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ Δ) (hne : p ≠ 0) : coeffsOfPoly d Δ p ≠ 0 := by
  intro h0
  apply hne
  rw [← polyOfCoeffs_coeffsOfPoly hp, h0]
  simp [polyOfCoeffs]

lemma eval_polyOfCoeffs (d Δ : ℕ) (c : Fin (numMonoms d Δ) → ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (polyOfCoeffs d Δ c) =
      ∑ i : Fin (numMonoms d Δ), c i * ∏ j : Fin d, (x j) ^ (monomOf d Δ i j) := by
  simp only [polyOfCoeffs, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]

/-- Universal evaluation polynomial on `(Fin d ⊕ Fin (numMonoms d Δ)) → ℝ`. -/
noncomputable def univEvalPoly (d Δ : ℕ) :
    MvPolynomial (Fin d ⊕ Fin (numMonoms d Δ)) ℝ :=
  ∑ i : Fin (numMonoms d Δ),
    MvPolynomial.X (Sum.inr i) * ∏ j : Fin d, MvPolynomial.X (Sum.inl j) ^ (monomOf d Δ i j)

lemma eval_univEvalPoly (d Δ : ℕ) (x : Fin d → ℝ) (c : Fin (numMonoms d Δ) → ℝ) :
    MvPolynomial.eval (Sum.elim x c) (univEvalPoly d Δ) =
      MvPolynomial.eval x (polyOfCoeffs d Δ c) := by
  rw [eval_polyOfCoeffs]
  simp [univEvalPoly, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_X]

private lemma isSemialgebraic_sign_eq {σ : Type*} (p : MvPolynomial σ ℝ) (sg : SignType) :
    TauCeti.IsSemialgebraic {z : σ → ℝ | SignType.sign (MvPolynomial.eval z p) = sg} := by
  cases sg with
  | zero =>
    convert TauCeti.isSemialgebraic_eval_eq_zero p using 1
    ext z; simp only [Set.mem_ofPred_eq]; exact sign_eq_zero_iff
  | pos =>
    convert TauCeti.isSemialgebraic_eval_pos p using 1
    ext z; simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy (MvPolynomial.eval z p) 0 with hn | hz | hp
      · rw [sign_neg hn] at h; cases h
      · rw [hz, sign_zero] at h; cases h
      · exact hp
    · exact sign_pos
  | neg =>
    convert TauCeti.isSemialgebraic_eval_neg p using 1
    ext z; simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy (MvPolynomial.eval z p) 0 with hn | hz | hp
      · exact hn
      · rw [hz, sign_zero] at h; cases h
      · rw [sign_pos hp] at h; cases h
    · exact sign_neg

/-- Equivalence between `SignType` and `Fin 3`, witnessing `Fintype SignType`. -/
private def signTypeEquivFin3 : SignType ≃ Fin 3 where
  toFun := fun s ↦ match s with | .zero => 0 | .pos => 1 | .neg => 2
  invFun := fun i ↦ match i with | 0 => .zero | 1 => .pos | 2 => .neg
  left_inv := fun s ↦ by cases s <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

private local instance instFintypeSignType : Fintype SignType :=
  Fintype.ofEquiv (Fin 3) signTypeEquivFin3.symm

/-- **Universal Parameterized Cut CAD**: for fixed constants `d s_U Δ_U Δ_0 : ℕ`, there exist
uniform constants `M_cells s_W Δ_W s_Z Δ_Z : ℕ` such that for EVERY semialgebraic set `U ⊆ ℝ^d` of
complexity `(s_U, Δ_U)` and EVERY nonzero polynomial `g : MvPolynomial (Fin d) ℝ` of degree
`≤ Δ_0`, the cut `U ∩ polyZeroSet g` is partitioned into at most `M_cells` nonempty connected
pieces `E_0, …, E_{r-1}` (indexed by `Fin r`, `r ≤ M_cells`), where each piece `E_γ` has a
dimension `e_γ < d` and a coordinate projection `π_γ : (Fin d → ℝ) → (Fin e_γ → ℝ)` (`x ↦ x ∘ ι_γ`)
such that:
1. `E_γ ⊆ U ∩ polyZeroSet g` and `E_γ` is connected;
2. `π_γ` restricts to an open embedding `E_γ → (Fin e_γ → ℝ)` onto an open connected semialgebraic
   set `W_γ := π_γ '' E_γ` of description complexity `(s_W, Δ_W)`;
3. for EVERY polynomial `h : MvPolynomial (Fin d) ℝ` of degree `≤ Δ_0`, the projected zero set
   `π_γ '' (E_γ ∩ polyZeroSet h)` has description complexity `(s_Z, Δ_Z)` in `Fin e_γ → ℝ`! -/
theorem exists_universal_cut_cad (d s_U Δ_U Δ_0 : ℕ) :
    ∃ M_cells s_W Δ_W s_Z Δ_Z : ℕ,
      ∀ (U : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_U Δ_U U →
        ∀ (g : MvPolynomial (Fin d) ℝ), g ≠ 0 → g.totalDegree ≤ Δ_0 →
          ∃ (r : ℕ) (_ : r ≤ M_cells)
            (E : Fin r → Set (Fin d → ℝ))
            (e : Fin r → ℕ) (_ : ∀ γ, e γ < d)
            (ι : ∀ γ, Fin (e γ) → Fin d),
            (∀ γ, E γ ⊆ U ∩ polyZeroSet g) ∧
            (∀ x ∈ U ∩ polyZeroSet g, ∃ γ, x ∈ E γ) ∧
            (∀ γ, IsConnected (E γ)) ∧
            (∀ γ, Topology.IsOpenEmbedding (fun x : E γ ↦ x.1 ∘ ι γ)) ∧
            (∀ γ, HasBoundedDescriptionComplexity s_W Δ_W ((fun x ↦ x ∘ ι γ) '' E γ)) ∧
            (∀ γ (h : MvPolynomial (Fin d) ℝ), h.totalDegree ≤ Δ_0 →
              HasBoundedDescriptionComplexity s_Z Δ_Z
                ((fun x ↦ x ∘ ι γ) '' (E γ ∩ polyZeroSet h))) := by
  classical
  -- Parameter vector type `Fin M` encoding `s_U` polynomials of degree `≤ Δ_U` plus 1 polynomial
  -- `g` of degree `≤ Δ_0`.
  let N_U := numMonoms d Δ_U
  let N_0 := numMonoms d Δ_0
  let ParamIdx := (Fin s_U × Fin N_U) ⊕ Fin N_0
  let M : ℕ := Fintype.card ParamIdx
  let eParam : ParamIdx ≃ Fin M := Fintype.equivFin ParamIdx
  let idxToSpace : Fin d → Fin (M + d) := fun j ↦ prependIdxEquiv (Sum.inl j)
  let idxToParam : ParamIdx → Fin (M + d) := fun p ↦ prependIdxEquiv (Sum.inr (eParam p))
  -- Polynomial evaluating the `a`-th polynomial of `U` on `Fin (M + d) → ℝ`.
  let polyU (a : Fin s_U) : MvPolynomial (Fin (M + d)) ℝ :=
    MvPolynomial.rename (Sum.elim idxToSpace (fun i ↦ idxToParam (Sum.inl (a, i))))
      (univEvalPoly d Δ_U)
  -- Polynomial evaluating `g` on `Fin (M + d) → ℝ`.
  let polyG : MvPolynomial (Fin (M + d)) ℝ :=
    MvPolynomial.rename (Sum.elim idxToSpace (fun i ↦ idxToParam (Sum.inr i)))
      (univEvalPoly d Δ_0)
  have hpolyU_eval : ∀ (a : Fin s_U) (x : Fin d → ℝ) (θ : Fin M → ℝ),
      MvPolynomial.eval (prependVec x θ) (polyU a) =
        MvPolynomial.eval x (polyOfCoeffs d Δ_U fun i ↦ θ (eParam (Sum.inl (a, i)))) := by
    intro a x θ
    rw [← eval_univEvalPoly, MvPolynomial.eval_rename]
    congr 1; congr 1; funext s; rcases s with j | i
    · simpa [idxToSpace] using prependVec_apply_equiv x θ (Sum.inl j)
    · simpa [idxToParam] using prependVec_apply_equiv x θ (Sum.inr (eParam (Sum.inl (a, i))))
  have hpolyG_eval : ∀ (x : Fin d → ℝ) (θ : Fin M → ℝ),
      MvPolynomial.eval (prependVec x θ) polyG =
        MvPolynomial.eval x (polyOfCoeffs d Δ_0 fun i ↦ θ (eParam (Sum.inr i))) := by
    intro x θ
    rw [← eval_univEvalPoly, MvPolynomial.eval_rename]
    congr 1; congr 1; funext s; rcases s with j | i
    · simpa [idxToSpace] using prependVec_apply_equiv x θ (Sum.inl j)
    · simpa [idxToParam] using prependVec_apply_equiv x θ (Sum.inr (eParam (Sum.inr i)))
  -- For each Boolean sign formula `Ψ_U : (Fin s_U → SignType) → Bool`, build ONE CAD of `ℝ^{M+d}`
  -- adapted to `𝒰 Ψ_U`, and extract uniform cell-count and complexity bounds.
  let Formula := (Fin s_U → SignType) → Bool
  have hper_formula : ∀ Ψ_U : Formula,
      ∃ M_f sW_f ΔW_f sZ_f ΔZ_f : ℕ,
        ∀ (pU : Fin s_U → MvPolynomial (Fin d) ℝ), (∀ a, (pU a).totalDegree ≤ Δ_U) →
          ∀ (g : MvPolynomial (Fin d) ℝ), g ≠ 0 → g.totalDegree ≤ Δ_0 →
            let U := {x : Fin d → ℝ |
              Ψ_U (fun a ↦ SignType.sign (MvPolynomial.eval x (pU a))) = true}
            ∃ (r : ℕ) (_ : r ≤ M_f)
              (E : Fin r → Set (Fin d → ℝ))
              (e : Fin r → ℕ) (_ : ∀ γ, e γ < d)
              (ι : ∀ γ, Fin (e γ) → Fin d),
              (∀ γ, E γ ⊆ U ∩ polyZeroSet g) ∧
              (∀ x ∈ U ∩ polyZeroSet g, ∃ γ, x ∈ E γ) ∧
              (∀ γ, IsConnected (E γ)) ∧
              (∀ γ, Topology.IsOpenEmbedding (fun x : E γ ↦ x.1 ∘ ι γ)) ∧
              (∀ γ, HasBoundedDescriptionComplexity sW_f ΔW_f ((fun x ↦ x ∘ ι γ) '' E γ)) ∧
              (∀ γ (h : MvPolynomial (Fin d) ℝ), h.totalDegree ≤ Δ_0 →
                HasBoundedDescriptionComplexity sZ_f ΔZ_f
                  ((fun x ↦ x ∘ ι γ) '' (E γ ∩ polyZeroSet h))) := by
    intro Ψ_U
    let Uset : Set (Fin (M + d) → ℝ) :=
      ⋃ sg ∈ (Finset.univ : Finset (Fin s_U → SignType)).filter (fun sg ↦ Ψ_U sg = true),
        ⋂ a : Fin s_U, {z | SignType.sign (MvPolynomial.eval z (polyU a)) = sg a}
    let Gzero : Set (Fin (M + d) → ℝ) := {z | MvPolynomial.eval z polyG = 0}
    let Gnz : Set (Fin (M + d) → ℝ) :=
      ⋃ i : Fin N_0, {z | MvPolynomial.eval z (MvPolynomial.X (idxToParam (Sum.inr i))) ≠ 0}
    let 𝒰 : Set (Fin (M + d) → ℝ) := Uset ∩ Gzero ∩ Gnz
    have h𝒰_sem : TauCeti.IsSemialgebraic 𝒰 := by
      refine ((TauCeti.IsSemialgebraic.biUnion (Finset.finite_toSet _) fun sg _ ↦
        TauCeti.IsSemialgebraic.iInter fun a ↦ isSemialgebraic_sign_eq (polyU a) (sg a)).inter
        (TauCeti.isSemialgebraic_eval_eq_zero polyG)).inter
        (TauCeti.IsSemialgebraic.iUnion fun i ↦ TauCeti.isSemialgebraic_eval_ne_zero _)
    obtain ⟨𝒞, h𝒞_cad, h𝒞_adapt⟩ := h𝒰_sem.exists_isCAD_subset_or_disjoint
    have h𝒞_fin : 𝒞.Finite := h𝒞_cad.finite
    let subCells : Finset (Set (Fin (M + d) → ℝ)) :=
      h𝒞_fin.toFinset.filter fun E ↦ E ⊆ 𝒰
    -- For every `E ∈ subCells`, extract its fixed fiber dimension `e < d`, injection `ι`, and
    -- uniform complexity bounds for `W` and `Z`!
    have hcell_data : ∀ E : subCells,
        ∃ (e : ℕ) (_ : e < d) (ι : Fin e → Fin d) (sW ΔW sZ ΔZ : ℕ),
          (∀ θ : Fin M → ℝ, (cadFiber E.1 θ).Nonempty →
            IsConnected (cadFiber E.1 θ) ∧
            Topology.IsOpenEmbedding (fun x : cadFiber E.1 θ ↦ x.1 ∘ ι)) ∧
          (∀ θ : Fin M → ℝ,
            HasBoundedDescriptionComplexity sW ΔW ((fun x ↦ x ∘ ι) '' cadFiber E.1 θ)) ∧
          (∀ (θ : Fin M → ℝ) (h : MvPolynomial (Fin d) ℝ), h.totalDegree ≤ Δ_0 →
            HasBoundedDescriptionComplexity sZ ΔZ
              ((fun x ↦ x ∘ ι) '' (cadFiber E.1 θ ∩ polyZeroSet h))) := by
      intro E
      have hE_mem : E.1 ∈ 𝒞 := h𝒞_fin.mem_toFinset.mp (Finset.mem_filter.mp E.2).1
      have hE_sub : E.1 ⊆ 𝒰 := (Finset.mem_filter.mp E.2).2
      obtain ⟨e, he_le, ι, hι_inj, hfib⟩ := isCAD_fiber_openEmbedding h𝒞_cad hE_mem
      -- Show `e < d`: pick any point `z₀ ∈ E.1` (nonempty since `E.1` is connected).
      have he_lt : e < d := by
        obtain ⟨z₀, hz₀⟩ := (h𝒞_cad.isConnected hE_mem).nonempty
        let x₀ : Fin d → ℝ := fun j ↦ z₀ (prependIdxEquiv (Sum.inl j))
        let θ₀ : Fin M → ℝ := fun r ↦ z₀ (prependIdxEquiv (Sum.inr r))
        have hz₀_eq : prependVec x₀ θ₀ = z₀ := by
          ext k
          rw [prependVec_eq_comp_symm]
          simp only [Function.comp_apply]
          generalize h : (prependIdxEquiv (M := M) (d := d)).symm k = s
          have hk : prependIdxEquiv s = k := by rw [← h, Equiv.apply_symm_apply]
          rcases s with j | r <;> simp [x₀, θ₀, hk]
        have hx₀_mem : x₀ ∈ cadFiber E.1 θ₀ := by simpa [cadFiber, hz₀_eq] using hz₀
        have hfib0 := hfib θ₀ ⟨x₀, hx₀_mem⟩
        let g₀ : MvPolynomial (Fin d) ℝ :=
          polyOfCoeffs d Δ_0 fun i ↦ θ₀ (eParam (Sum.inr i))
        have hz₀_𝒰 : z₀ ∈ 𝒰 := hE_sub hz₀
        have hg₀_ne : g₀ ≠ 0 := by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz₀_𝒰.2
          simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, idxToParam] at hi
          intro hg0
          have hcoeff := congrArg (fun p ↦ p.coeff (monomOf d Δ_0 i)) hg0
          simp only [g₀, coeff_polyOfCoeffs, AddMonoidAlgebra.coeff_zero,
            Finsupp.zero_apply] at hcoeff
          exact hi (by simpa [θ₀] using hcoeff)
        have hsub0 : cadFiber E.1 θ₀ ⊆ polyZeroSet g₀ := by
          intro x hx
          have hx𝒰 : prependVec x θ₀ ∈ 𝒰 := hE_sub hx
          have hgz : MvPolynomial.eval (prependVec x θ₀) polyG = 0 := hx𝒰.1.2
          rw [hpolyG_eval] at hgz
          exact hgz
        exact fiber_dim_lt_of_subset_polyZeroSet he_le hι_inj ⟨x₀, hx₀_mem⟩ hfib0.2 hg₀_ne hsub0
      -- Uniform complexity of `W_E(θ) = (fun x ↦ x ∘ ι) '' cadFiber E θ`.
      have hE_sem : TauCeti.IsSemialgebraic E.1 := h𝒞_cad.isSemialgebraic hE_mem
      let S_W : Set (Fin e ⊕ Fin M → ℝ) :=
        {w | ∃ x : Fin d → ℝ,
          Sum.elim w x ∈
            {q : (Fin e ⊕ Fin M) ⊕ Fin d → ℝ |
              prependVec (q ∘ Sum.inr) (q ∘ Sum.inl ∘ Sum.inr) ∈ E.1} ∩
            ⋂ l : Fin e,
              {q : (Fin e ⊕ Fin M) ⊕ Fin d → ℝ |
                MvPolynomial.eval q (MvPolynomial.X (Sum.inr (ι l))) =
                MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl l)))}}
      have hSW_sem : TauCeti.IsSemialgebraic S_W := by
        let ρ : Fin (M + d) → (Fin e ⊕ Fin M) ⊕ Fin d := fun k ↦
          match (prependIdxEquiv (M := M) (d := d)).symm k with
          | Sum.inl j => Sum.inr j
          | Sum.inr r => Sum.inl (Sum.inr r)
        have hpre_eq : {q : (Fin e ⊕ Fin M) ⊕ Fin d → ℝ |
            prependVec (q ∘ Sum.inr) (q ∘ Sum.inl ∘ Sum.inr) ∈ E.1} =
            (fun q ↦ q ∘ ρ) ⁻¹' E.1 := by
          ext q
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          have hvec : prependVec (q ∘ Sum.inr) (q ∘ Sum.inl ∘ Sum.inr) = q ∘ ρ := by
            ext k; rw [prependVec_eq_comp_symm]; simp only [Function.comp_apply, ρ]
            cases (prependIdxEquiv (M := M) (d := d)).symm k <;> rfl
          rw [hvec]
        have h1 : TauCeti.IsSemialgebraic
            ((fun q : (Fin e ⊕ Fin M) ⊕ Fin d → ℝ ↦ q ∘ ρ) ⁻¹' E.1) :=
          hE_sem.preimage_comp ρ
        rw [← hpre_eq] at h1
        exact (h1.inter (TauCeti.IsSemialgebraic.iInter fun l ↦
          TauCeti.isSemialgebraic_eval_eq _ _)).setOf_exists_sumElim
      obtain ⟨sW, ΔW, hSW_comp⟩ := exists_hasBoundedDescriptionComplexity_slices hSW_sem
      -- Uniform complexity of `Z_E(θ, a) = (fun x ↦ x ∘ ι) '' (cadFiber E θ ∩ polyZeroSet h_a)`.
      let S_Z : Set (Fin e ⊕ (Fin M ⊕ Fin N_0) → ℝ) :=
        {w | ∃ x : Fin d → ℝ,
          Sum.elim w x ∈
            {q : (Fin e ⊕ (Fin M ⊕ Fin N_0)) ⊕ Fin d → ℝ |
              prependVec (q ∘ Sum.inr) (q ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) ∈ E.1} ∩
            (⋂ l : Fin e,
              {q : (Fin e ⊕ (Fin M ⊕ Fin N_0)) ⊕ Fin d → ℝ |
                MvPolynomial.eval q (MvPolynomial.X (Sum.inr (ι l))) =
                MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl l)))}) ∩
            {q : (Fin e ⊕ (Fin M ⊕ Fin N_0)) ⊕ Fin d → ℝ |
              MvPolynomial.eval q
                (MvPolynomial.rename
                  (Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inr (Sum.inr i))))
                  (univEvalPoly d Δ_0)) = 0}}
      have hSZ_sem : TauCeti.IsSemialgebraic S_Z := by
        let ρ₂ : Fin (M + d) → (Fin e ⊕ (Fin M ⊕ Fin N_0)) ⊕ Fin d := fun k ↦
          match (prependIdxEquiv (M := M) (d := d)).symm k with
          | Sum.inl j => Sum.inr j
          | Sum.inr r => Sum.inl (Sum.inr (Sum.inl r))
        have hpre_eq : {q : (Fin e ⊕ (Fin M ⊕ Fin N_0)) ⊕ Fin d → ℝ |
            prependVec (q ∘ Sum.inr) (q ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) ∈ E.1} =
            (fun q ↦ q ∘ ρ₂) ⁻¹' E.1 := by
          ext q
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          have hvec : prependVec (q ∘ Sum.inr) (q ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) = q ∘ ρ₂ := by
            ext k; rw [prependVec_eq_comp_symm]; simp only [Function.comp_apply, ρ₂]
            cases (prependIdxEquiv (M := M) (d := d)).symm k <;> rfl
          rw [hvec]
        have h1 : TauCeti.IsSemialgebraic
            ((fun q : (Fin e ⊕ (Fin M ⊕ Fin N_0)) ⊕ Fin d → ℝ ↦ q ∘ ρ₂) ⁻¹' E.1) :=
          hE_sem.preimage_comp ρ₂
        rw [← hpre_eq] at h1
        exact ((h1.inter (TauCeti.IsSemialgebraic.iInter fun l ↦
          TauCeti.isSemialgebraic_eval_eq _ _)).inter
          (TauCeti.isSemialgebraic_eval_eq_zero _)).setOf_exists_sumElim
      obtain ⟨sZ, ΔZ, hSZ_comp⟩ := exists_hasBoundedDescriptionComplexity_slices hSZ_sem
      refine ⟨e, he_lt, ι, sW, ΔW, sZ, ΔZ, hfib, fun θ ↦ ?_, fun θ h hh_deg ↦ ?_⟩
      · have hEq : (fun x ↦ x ∘ ι) '' cadFiber E.1 θ =
            {u : Fin e → ℝ | Sum.elim u θ ∈ S_W} := by
          ext u
          simp only [Set.mem_image, cadFiber, Set.mem_ofPred_eq, S_W, Set.mem_inter_iff,
            Set.mem_iInter, MvPolynomial.eval_X]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨x, ?_, fun l ↦ rfl⟩
            simpa [Function.comp_def] using hx
          · rintro ⟨x, hxE, hxe⟩
            refine ⟨x, ?_, funext hxe⟩
            simpa [Function.comp_def] using hxE
        rw [hEq]
        exact hSW_comp θ
      · let a : Fin N_0 → ℝ := coeffsOfPoly d Δ_0 h
        have hEq : (fun x ↦ x ∘ ι) '' (cadFiber E.1 θ ∩ polyZeroSet h) =
            {u : Fin e → ℝ | Sum.elim u (Sum.elim θ a) ∈ S_Z} := by
          ext u
          simp only [Set.mem_image, cadFiber, mem_polyZeroSet_iff, Set.mem_inter_iff,
            Set.mem_ofPred_eq, S_Z, Set.mem_iInter, MvPolynomial.eval_X, MvPolynomial.eval_rename]
          have hev_a : ∀ x : Fin d → ℝ,
              MvPolynomial.eval
                (Sum.elim (Sum.elim u (Sum.elim θ a)) x ∘
                  Sum.elim Sum.inr fun i ↦ Sum.inl (Sum.inr (Sum.inr i)))
                (univEvalPoly d Δ_0) = MvPolynomial.eval x h := fun x ↦ by
            have hcomp : Sum.elim (Sum.elim u (Sum.elim θ a)) x ∘
                Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inr (Sum.inr i))) = Sum.elim x a := by
              ext s; rcases s with j | i <;> rfl
            rw [hcomp, eval_univEvalPoly, polyOfCoeffs_coeffsOfPoly hh_deg]
          constructor
          · rintro ⟨x, ⟨hxE, hxh⟩, rfl⟩
            refine ⟨x, ⟨?_, fun l ↦ rfl⟩, by rw [hev_a]; exact hxh⟩
            simpa [Function.comp_def] using hxE
          · rintro ⟨x, ⟨hxE, hxe⟩, hxh⟩
            refine ⟨x, ⟨?_, by rwa [hev_a] at hxh⟩, funext hxe⟩
            simpa [Function.comp_def] using hxE
        rw [hEq]
        exact hSZ_comp (Sum.elim θ a)
    choose e_of he_of ι_of sW_of ΔW_of sZ_of ΔZ_of hfib_of hSW_of hSZ_of using hcell_data
    let M_f := subCells.card
    let sW_f := (Finset.univ : Finset subCells).sup sW_of
    let ΔW_f := (Finset.univ : Finset subCells).sup ΔW_of
    let sZ_f := (Finset.univ : Finset subCells).sup sZ_of
    let ΔZ_f := (Finset.univ : Finset subCells).sup ΔZ_of
    refine ⟨M_f, sW_f, ΔW_f, sZ_f, ΔZ_f, fun pU hpU g hg_ne hg_deg ↦ ?_⟩
    -- Build parameter vector `θ : Fin M → ℝ` encoding `(pU, g)`.
    let θ : Fin M → ℝ := fun k ↦ match eParam.symm k with
      | Sum.inl (a, i) => coeffsOfPoly d Δ_U (pU a) i
      | Sum.inr i => coeffsOfPoly d Δ_0 g i
    have hθ_U : ∀ (a : Fin s_U) (x : Fin d → ℝ),
        MvPolynomial.eval (prependVec x θ) (polyU a) = MvPolynomial.eval x (pU a) := by
      intro a x
      rw [hpolyU_eval]
      have hfun : (fun i ↦ θ (eParam (Sum.inl (a, i)))) = coeffsOfPoly d Δ_U (pU a) := by
        ext i; simp [θ]
      rw [hfun, polyOfCoeffs_coeffsOfPoly (hpU a)]
    have hθ_G : ∀ x : Fin d → ℝ,
        MvPolynomial.eval (prependVec x θ) polyG = MvPolynomial.eval x g := by
      intro x
      rw [hpolyG_eval]
      have hfun : (fun i ↦ θ (eParam (Sum.inr i))) = coeffsOfPoly d Δ_0 g := by
        ext i; simp [θ]
      rw [hfun, polyOfCoeffs_coeffsOfPoly hg_deg]
    have hθ_nz : ∃ i : Fin N_0, θ (eParam (Sum.inr i)) ≠ 0 := by
      have hne := coeffsOfPoly_ne_zero hg_deg hg_ne
      by_contra hall; push Not at hall
      exact hne (funext fun i ↦ by simpa [θ] using hall i)
    have hmem_𝒰 : ∀ x : Fin d → ℝ,
        prependVec x θ ∈ 𝒰 ↔
          Ψ_U (fun a ↦ SignType.sign (MvPolynomial.eval x (pU a))) = true ∧
          MvPolynomial.eval x g = 0 := by
      intro x
      simp only [𝒰, Uset, Gzero, Gnz, Set.mem_inter_iff, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_ofPred_eq,
        MvPolynomial.eval_X, idxToParam, hθ_U, hθ_G]
      constructor
      · rintro ⟨⟨⟨sg, hsg, hEq⟩, hgx⟩, _⟩
        have hfun : (fun a ↦ SignType.sign (MvPolynomial.eval x (pU a))) = sg := funext hEq
        rw [hfun]; exact ⟨hsg, hgx⟩
      · rintro ⟨hΨ, hgx⟩
        refine ⟨⟨⟨fun a ↦ SignType.sign (MvPolynomial.eval x (pU a)), hΨ, fun _ ↦ rfl⟩, hgx⟩, ?_⟩
        obtain ⟨i, hi⟩ := hθ_nz
        refine ⟨i, ?_⟩
        rw [prependVec_apply_equiv x θ (Sum.inr (eParam (Sum.inr i))), Sum.elim_inr]
        exact hi
    -- Keep the nonempty fibers among `E ∈ subCells`.
    let active : Finset subCells :=
      Finset.univ.filter fun E : subCells ↦ (cadFiber E.1 θ).Nonempty
    let eAct : Fin active.card ≃ active := active.equivFin.symm
    have hcard_le : active.card ≤ M_f := by
      calc active.card ≤ (Finset.univ : Finset subCells).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = M_f := by simp [M_f]
    refine ⟨active.card, hcard_le,
      fun γ ↦ cadFiber (eAct γ).1.1 θ,
      fun γ ↦ e_of (eAct γ).1,
      fun γ ↦ he_of (eAct γ).1,
      fun γ ↦ ι_of (eAct γ).1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro γ x hx
      have hsub := (Finset.mem_filter.mp (eAct γ).1.2).2
      exact (hmem_𝒰 x).mp (hsub hx)
    · intro x hx
      have hx𝒰 : prependVec x θ ∈ 𝒰 := (hmem_𝒰 x).mpr hx
      obtain ⟨E, ⟨hE_mem, hxE⟩, _⟩ := h𝒞_cad.isPartition.2 (prependVec x θ)
      have hE_sub : E ⊆ 𝒰 := by
        rcases h𝒞_adapt E hE_mem with hsub | hdisj
        · exact hsub
        · exact (Set.disjoint_left.mp hdisj hxE hx𝒰).elim
      let Esub : subCells := ⟨E, Finset.mem_filter.mpr ⟨h𝒞_fin.mem_toFinset.mpr hE_mem, hE_sub⟩⟩
      have hEact : Esub ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxE⟩⟩
      refine ⟨eAct.symm ⟨Esub, hEact⟩, ?_⟩
      simpa [cadFiber, Esub] using hxE
    · intro γ
      exact (hfib_of (eAct γ).1 θ (Finset.mem_filter.mp (eAct γ).2).2).1
    · intro γ
      exact (hfib_of (eAct γ).1 θ (Finset.mem_filter.mp (eAct γ).2).2).2
    · intro γ
      exact hasBoundedDescriptionComplexity_mono'
        (Finset.le_sup (f := sW_of) (Finset.mem_univ (eAct γ).1))
        (Finset.le_sup (f := ΔW_of) (Finset.mem_univ (eAct γ).1))
        (hSW_of (eAct γ).1 θ)
    · intro γ h hh_deg
      exact hasBoundedDescriptionComplexity_mono'
        (Finset.le_sup (f := sZ_of) (Finset.mem_univ (eAct γ).1))
        (Finset.le_sup (f := ΔZ_of) (Finset.mem_univ (eAct γ).1))
        (hSZ_of (eAct γ).1 θ h hh_deg)
  choose M_f sW_f ΔW_f sZ_f ΔZ_f h_f using hper_formula
  refine ⟨(Finset.univ : Finset Formula).sup M_f,
    (Finset.univ : Finset Formula).sup sW_f,
    (Finset.univ : Finset Formula).sup ΔW_f,
    (Finset.univ : Finset Formula).sup sZ_f,
    (Finset.univ : Finset Formula).sup ΔZ_f, ?_⟩
  intro U hU g hg_ne hg_deg
  obtain ⟨pU, Ψ_prop, hpU_deg, rfl⟩ := hU
  let Ψ_U : Formula := fun sg ↦ decide (Ψ_prop sg)
  have hU_eq : {x : Fin d → ℝ | Ψ_prop fun a ↦ SignType.sign (MvPolynomial.eval x (pU a))} =
      {x : Fin d → ℝ | Ψ_U (fun a ↦ SignType.sign (MvPolynomial.eval x (pU a))) = true} := by
    ext x; simp [Ψ_U]
  rw [hU_eq]
  obtain ⟨r, hr, E, e, he, ι, h1, h2, h3, h4, h5, h6⟩ := h_f Ψ_U pU hpU_deg g hg_ne hg_deg
  refine ⟨r, hr.trans (Finset.le_sup (f := M_f) (Finset.mem_univ Ψ_U)),
    E, e, he, ι, h1, h2, h3, h4, fun γ ↦ ?_, fun γ h hh ↦ ?_⟩
  · exact hasBoundedDescriptionComplexity_mono'
      (Finset.le_sup (f := sW_f) (Finset.mem_univ Ψ_U))
      (Finset.le_sup (f := ΔW_f) (Finset.mem_univ Ψ_U)) (h5 γ)
  · exact hasBoundedDescriptionComplexity_mono'
      (Finset.le_sup (f := sZ_f) (Finset.mem_univ Ψ_U))
      (Finset.le_sup (f := ΔZ_f) (Finset.mem_univ Ψ_U)) (h6 γ h hh)
where
  hasBoundedDescriptionComplexity_mono' {e s₁ s₂ Δ₁ Δ₂ : ℕ} {S : Set (Fin e → ℝ)}
      (hs : s₁ ≤ s₂) (hΔ : Δ₁ ≤ Δ₂) (h : HasBoundedDescriptionComplexity s₁ Δ₁ S) :
      HasBoundedDescriptionComplexity s₂ Δ₂ S := by
    obtain ⟨p, Ψ, hp, rfl⟩ := h
    let p' : Fin s₂ → MvPolynomial (Fin e) ℝ :=
      fun j ↦ if hj : j.1 < s₁ then p ⟨j.1, hj⟩ else 0
    let Ψ' : (Fin s₂ → SignType) → Prop :=
      fun sig ↦ Ψ fun i ↦ sig ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩
    refine ⟨p', Ψ', fun j ↦ ?_, ?_⟩
    · dsimp only [p']; split_ifs with hj
      · exact (hp ⟨j.1, hj⟩).trans hΔ
      · simp
    · ext x
      simp only [Set.mem_ofPred_eq, Ψ', p']
      have hEq : (fun i : Fin s₁ ↦
          SignType.sign (MvPolynomial.eval x (if hj : i.1 < s₁ then p ⟨i.1, hj⟩ else 0))) =
          (fun i : Fin s₁ ↦ SignType.sign (MvPolynomial.eval x (p i))) := by
        funext i; simp [i.2]
      rw [hEq]

end UniversalCutCAD

end

end Papers.arxiv_2504_05861
