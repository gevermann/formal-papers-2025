module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Lucas Michel, Erika
   Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm
   Zénaïdi, "Projective Delineability for Single Cell Construction", arXiv:2508.00512,
   https://arxiv.org/abs/2508.00512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00512.CyclicOrder
public import Papers.arxiv_2508_00512.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delineability Reductions and Sign-Invariance Theorems

This module proves:
* **Lemma 3.1 (`thm:del:pdel`)** [Michel et al. 2024, Cor. 1]: projective delineability plus
  sign-invariance of the leading coefficient implies delineability;
* **Lemma 3.2 (`thm:del:pdelopt`)**: projective delineability plus nonvanishing leading
  coefficient and no real roots at a sample point implies delineability (without requiring
  sign-invariance of the leading coefficient);
* **Theorem 4.1 (`thm:invariant:pdel`)**: all five clauses of projective root "ordering" for
  sign-invariance over bounded sectors, unbounded sectors, sections, and cylinders;
* **Theorem 2.3 (`thm:invariant`)** [Nalbach et al. 2024]: all five classical root-ordering
  clauses for sign-invariance of delineable polynomials.

## Main results

* `Papers.arxiv_2508_00512.isDelineable_of_projectivelyDelineable_of_signInvariant_ldcf`
* `Papers.arxiv_2508_00512.isDelineable_of_projectivelyDelineable_of_no_realRoots`
* `Papers.arxiv_2508_00512.signInvariant_sectorBetween_of_projectivelyDelineable`
* `Papers.arxiv_2508_00512.signInvariant_sectorBelow_of_projectivelyDelineable`
* `Papers.arxiv_2508_00512.signInvariant_sectorAbove_of_projectivelyDelineable`
* `Papers.arxiv_2508_00512.signInvariant_sectionGraph_of_projectivelyDelineable`
* `Papers.arxiv_2508_00512.signInvariant_cylinderSet_of_projectivelyDelineable`
* `Papers.arxiv_2508_00512.signInvariant_sectorBetween_of_delineable`
* `Papers.arxiv_2508_00512.signInvariant_sectorBelow_of_delineable`
* `Papers.arxiv_2508_00512.signInvariant_sectorAbove_of_delineable`
* `Papers.arxiv_2508_00512.signInvariant_sectionGraph_of_delineable`
* `Papers.arxiv_2508_00512.signInvariant_cylinderSet_of_delineable`
-/

public section

open Function MvPolynomial Polynomial Set Topology
open scoped OnePoint

namespace Papers.arxiv_2508_00512

/-! ### Helper: sorting disjoint continuous real-valued functions on a connected base -/

/-- Two continuous real-valued functions on a connected space whose graphs are disjoint are
strictly ordered everywhere in the same direction as at any sample point. -/
theorem continuous_lt_forall_of_ne {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hne : ∀ x, f x ≠ g x)
    {x₀ : X} (hlt : f x₀ < g x₀) (x : X) : f x < g x := by
  by_contra hge
  have hgt : g x < f x := lt_of_le_of_ne (not_lt.mp hge) (hne x).symm
  have hcont : Continuous (fun y ↦ g y - f y) := hg.sub hf
  have hmem : (0 : ℝ) ∈ range (fun y ↦ g y - f y) := by
    have hconn := isPreconnected_range hcont
    have h0 : (0 : ℝ) ∈ Icc (g x - f x) (g x₀ - f x₀) := ⟨by linarith, by linarith⟩
    exact hconn.Icc_subset ⟨x, rfl⟩ ⟨x₀, rfl⟩ h0
  obtain ⟨y, hy⟩ := hmem
  exact hne y (sub_eq_zero.mp hy).symm

/-- Given finitely many continuous real-valued functions on a connected space that are pairwise
distinct at every point, we can permute them into strictly increasing order everywhere. -/
private theorem exists_strictMono_perm_of_injective {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {k : ℕ} {f : Fin k → X → ℝ}
    (hf : ∀ j, Continuous (f j)) (hinj : ∀ x, Injective fun j ↦ f j x) :
    ∃ σ : Equiv.Perm (Fin k), ∀ x, StrictMono fun j ↦ f (σ j) x := by
  classical
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  let S : Finset ℝ := Finset.univ.image fun j : Fin k ↦ f j x₀
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ (hinj x₀), Finset.card_univ, Fintype.card_fin]
  let e : Fin k ≃o S := S.orderIsoOfFin hcard
  have hex : ∀ j : Fin k, ∃ m : Fin k, f m x₀ = (e j).1 := fun j ↦ by
    have hm : (e j).1 ∈ S := (e j).2
    simpa only [S, Finset.mem_image, Finset.mem_univ, true_and] using hm
  choose g hg using hex
  have hginj : Injective g := by
    intro a b hab
    apply e.injective
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨σ, fun x a b hab ↦ ?_⟩
  have hlt₀ : f (σ a) x₀ < f (σ b) x₀ := by
    change f (g a) x₀ < f (g b) x₀
    rw [hg a, hg b]
    exact e.strictMono hab
  exact continuous_lt_forall_of_ne (hf (σ a)) (hf (σ b))
    (fun y h ↦ hab.ne (σ.injective (hinj y h))) hlt₀ x

/-- Continuous extraction of the real coordinate of a `ℙ`-valued function that avoids `∞`. -/
private theorem continuous_affineChart_comp {X : Type*} [TopologicalSpace X]
    {θ : X → OnePoint ℝ} (hθ : Continuous θ) (hne : ∀ x, θ x ≠ ∞) :
    Continuous (fun x ↦ OnePoint.affineChart (θ x)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hopen : IsOpen (OnePoint.affineChart (𝕜 := ℝ)).source := OnePoint.affineChart.open_source
  have hmem : θ x ∈ (OnePoint.affineChart (𝕜 := ℝ)).source := by
    simpa [OnePoint.affineChart_source] using hne x
  exact (OnePoint.affineChart.continuousOn.continuousAt (hopen.mem_nhds hmem)).comp
    hθ.continuousAt

private theorem coe_affineChart_of_ne_infty {z : OnePoint ℝ} (hz : z ≠ ∞) :
    ((OnePoint.affineChart z : ℝ) : OnePoint ℝ) = z := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hz
  | coe t => simp [OnePoint.affineChart_coe]

/-! ### Lemma 3.1 (`thm:del:pdel`) and Lemma 3.2 (`thm:del:pdelopt`) -/

/-- **Lemma 3.1 (`thm:del:pdel`)** (Delineability and Projective Delineability,
Michel et al. 2024 Cor. 1, `main.tex:669-672`):
if `p` of level `i + 1` is projectively delineable on a connected set `R ⊆ ℝⁱ` and
`ldcf_{x_{i+1}}(p)` is sign-invariant on `R`, then `p` is delineable on `R`.
(Generalized from `i ∈ ℕ_{>0}` to all `i ∈ ℕ`.) -/
theorem isDelineable_of_projectivelyDelineable_of_signInvariant_ldcf {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R) {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    (hldcf : SignInvariantPoly (ldcfLast p) R) :
    IsDelineable p R := by
  classical
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  obtain ⟨r₀, hr₀⟩ := hR.nonempty
  let r₀' : R := ⟨r₀, hr₀⟩
  by_cases hld0 : MvPolynomial.eval r₀ (ldcfLast p) = 0
  · -- Case 1: `ldcf(p)` vanishes identically on `R`, so `∞` is a projective root everywhere.
    have hall0 : ∀ r : R, MvPolynomial.eval r.1 (ldcfLast p) = 0 := by
      intro r
      have hs := hldcf.sign_eq r.2 hr₀
      rw [hld0, sign_zero] at hs
      exact sign_eq_zero_iff.mp hs
    have hinf_root : ∀ r : R, IsProjRoot (degLast p) (fiberPoly p r) ∞ := fun r ↦ by
      rw [isProjRoot_infty_iff, coeff_degLast_fiberPoly]
      exact hall0 r
    obtain ⟨jInf, hjInf⟩ := (D.isProjRoot_iff r₀' ∞).mp (hinf_root r₀')
    -- Because `R` is connected and the sheets are disjoint, `D.root jInf` is identically `∞`.
    have hjInf_const : ∀ r : R, D.root jInf r = ∞ := by
      set S : Set R := {r | D.root jInf r = ∞}
      have hS_closed : IsClosed S := isClosed_eq (D.continuous_root jInf) continuous_const
      have hcompl : Sᶜ = ⋃ (k : Fin D.count) (_ : k ≠ jInf), {r | D.root k r = ∞} := by
        ext r
        simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, S]
        constructor
        · intro hne
          obtain ⟨k, hk⟩ := (D.isProjRoot_iff r ∞).mp (hinf_root r)
          exact ⟨k, fun heq ↦ hne (heq ▸ hk), hk⟩
        · rintro ⟨k, hkne, hk⟩ heq
          exact hkne (D.injective_root r (hk.trans heq.symm))
      have hS_open : IsOpen S := by
        rw [← isClosed_compl_iff, hcompl]
        exact isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦
          isClosed_eq (D.continuous_root k) continuous_const
      have hS_univ : S = univ := by
        rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hempty | huniv
        · exact absurd (hempty ▸ hjInf : r₀' ∈ (∅ : Set R)) (notMem_empty r₀')
        · exact huniv
      intro r
      exact Set.eq_univ_iff_forall.mp hS_univ r
    -- The remaining `D.count - 1` sheets avoid `∞` everywhere and give real root functions.
    let eFin : Fin (D.count - 1) ≃ {k : Fin D.count // k ≠ jInf} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
    have hne_inf (j : Fin (D.count - 1)) (r : R) : D.root (eFin j).1 r ≠ ∞ := fun h ↦
      (eFin j).2 (D.injective_root r (h.trans (hjInf_const r).symm))
    let f : Fin (D.count - 1) → R → ℝ := fun j r ↦ OnePoint.affineChart (D.root (eFin j).1 r)
    have hf_cont : ∀ j, Continuous (f j) := fun j ↦
      continuous_affineChart_comp (D.continuous_root (eFin j).1) (hne_inf j)
    have hf_inj : ∀ r : R, Injective fun j ↦ f j r := fun r a b hab ↦ by
      apply eFin.injective
      apply Subtype.ext
      apply D.injective_root r
      dsimp only
      rw [← coe_affineChart_of_ne_infty (hne_inf a r),
        ← coe_affineChart_of_ne_infty (hne_inf b r)]
      exact congrArg ((↑) : ℝ → OnePoint ℝ) hab
    obtain ⟨σ, hσ⟩ := exists_strictMono_perm_of_injective hf_cont hf_inj
    exact isDelineable_iff.mpr ⟨{
      count := D.count - 1
      root := fun j r ↦ f (σ j) r
      continuous_root := fun j ↦ hf_cont (σ j)
      strictMono_root := hσ
      multiplicity := fun j ↦ D.multiplicity (eFin (σ j)).1
      multiplicity_pos := fun j ↦ D.multiplicity_pos (eFin (σ j)).1
      isRoot_iff := fun r t ↦ by
        rw [← isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1) t, D.isProjRoot_iff]
        constructor
        · rintro ⟨k, hk⟩
          have hk_ne : k ≠ jInf := fun heq ↦
            OnePoint.coe_ne_infty t (hk.symm.trans (heq ▸ hjInf_const r))
          let j₀ := σ.symm (eFin.symm ⟨k, hk_ne⟩)
          refine ⟨j₀, ?_⟩
          have hidx : (eFin (σ j₀)).1 = k := by simp [j₀]
          have hcoe : ((f (σ j₀) r : ℝ) : OnePoint ℝ) = (t : OnePoint ℝ) := by
            rw [coe_affineChart_of_ne_infty (hne_inf (σ j₀) r), hidx, hk]
          exact OnePoint.coe_eq_coe.mp hcoe
        · rintro ⟨j, rfl⟩
          exact ⟨(eFin (σ j)).1, (coe_affineChart_of_ne_infty (hne_inf (σ j) r)).symm⟩
      rootMultiplicity_root := fun r j ↦ by
        have h := D.projRootMultiplicity_root r (eFin (σ j)).1
        rw [← coe_affineChart_of_ne_infty (hne_inf (σ j) r), projRootMultiplicity_coe] at h
        exact h
    }⟩
  · -- Case 2: `ldcf(p)` is nonzero everywhere on `R`, so no projective root is `∞`.
    have hall_ne : ∀ r : R, MvPolynomial.eval r.1 (ldcfLast p) ≠ 0 := by
      intro r hr
      have hs := hldcf.sign_eq r.2 hr₀
      rw [hr, sign_zero] at hs
      exact hld0 (sign_eq_zero_iff.mp hs.symm)
    have hne_inf (j : Fin D.count) (r : R) : D.root j r ≠ ∞ := by
      intro hinf
      have hroot : IsProjRoot (degLast p) (fiberPoly p r) ∞ :=
        (D.isProjRoot_iff r ∞).mpr ⟨j, hinf⟩
      rw [isProjRoot_infty_iff, coeff_degLast_fiberPoly] at hroot
      exact hall_ne r hroot
    let f : Fin D.count → R → ℝ := fun j r ↦ OnePoint.affineChart (D.root j r)
    have hf_cont : ∀ j, Continuous (f j) := fun j ↦
      continuous_affineChart_comp (D.continuous_root j) (hne_inf j)
    have hf_inj : ∀ r : R, Injective fun j ↦ f j r := fun r a b hab ↦ by
      apply D.injective_root r
      dsimp only
      rw [← coe_affineChart_of_ne_infty (hne_inf a r),
        ← coe_affineChart_of_ne_infty (hne_inf b r)]
      exact congrArg ((↑) : ℝ → OnePoint ℝ) hab
    obtain ⟨σ, hσ⟩ := exists_strictMono_perm_of_injective hf_cont hf_inj
    exact isDelineable_iff.mpr ⟨{
      count := D.count
      root := fun j r ↦ f (σ j) r
      continuous_root := fun j ↦ hf_cont (σ j)
      strictMono_root := hσ
      multiplicity := fun j ↦ D.multiplicity (σ j)
      multiplicity_pos := fun j ↦ D.multiplicity_pos (σ j)
      isRoot_iff := fun r t ↦ by
        rw [← isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1) t, D.isProjRoot_iff]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨σ.symm k, ?_⟩
          have hcoe : ((f (σ (σ.symm k)) r : ℝ) : OnePoint ℝ) = (t : OnePoint ℝ) := by
            rw [coe_affineChart_of_ne_infty (hne_inf _ r), Equiv.apply_symm_apply, hk]
          exact OnePoint.coe_eq_coe.mp hcoe
        · rintro ⟨j, rfl⟩
          exact ⟨σ j, (coe_affineChart_of_ne_infty (hne_inf (σ j) r)).symm⟩
      rootMultiplicity_root := fun r j ↦ by
        have h := D.projRootMultiplicity_root r (σ j)
        rw [← coe_affineChart_of_ne_infty (hne_inf (σ j) r), projRootMultiplicity_coe] at h
        exact h
    }⟩

/-- **Lemma 3.2 (`thm:del:pdelopt`)** (`main.tex:676-683`):
if `p` of level `i + 1` is projectively delineable on `R ⊆ ℝⁱ`, `s ∈ R`,
`ldcf_{x_{i+1}}(p)(s) ≠ 0`, and `p(s, x_{i+1})` has no real roots, then `p` has no projective
roots on `R` and is therefore delineable on `R` (with `0` real root functions).
(Generalized from `i ∈ ℕ_{>0}` to all `i ∈ ℕ`.) -/
theorem isDelineable_of_projectivelyDelineable_of_no_realRoots {i : ℕ}
    {R : Set (Fin i → ℝ)} {s : Fin i → ℝ} (hs : s ∈ R)
    {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    (hldcf : MvPolynomial.eval s (ldcfLast p) ≠ 0)
    (hnoroot : ∀ t : ℝ, ¬(fiberPoly p s).IsRoot t) :
    IsDelineable p R := by
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  have hcount : D.count = 0 := by
    by_contra hne
    let j0 : Fin D.count := ⟨0, Nat.pos_of_ne_zero hne⟩
    have hproj : IsProjRoot (degLast p) (fiberPoly p s) (D.root j0 ⟨s, hs⟩) :=
      (D.isProjRoot_iff ⟨s, hs⟩ _).mpr ⟨j0, rfl⟩
    induction h : D.root j0 ⟨s, hs⟩ using OnePoint.rec with
    | infty =>
      rw [h, isProjRoot_infty_iff, coeff_degLast_fiberPoly] at hproj
      exact hldcf hproj
    | coe t =>
      rw [h, isProjRoot_coe_iff (natDegree_fiberPoly_le p s)] at hproj
      exact hnoroot t hproj
  exact isDelineable_iff.mpr ⟨{
    count := 0
    root := Fin.elim0
    continuous_root := fun j ↦ j.elim0
    strictMono_root := fun _ j ↦ j.elim0
    multiplicity := Fin.elim0
    multiplicity_pos := fun j ↦ j.elim0
    isRoot_iff := fun r t ↦ by
      constructor
      · intro hroot
        have hproj : IsProjRoot (degLast p) (fiberPoly p r.1) (t : OnePoint ℝ) :=
          (isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1) t).mpr hroot
        obtain ⟨j, _⟩ := (D.isProjRoot_iff r (t : OnePoint ℝ)).mp hproj
        have := j.isLt
        omega
      · rintro ⟨j, _⟩
        exact j.elim0
    rootMultiplicity_root := fun _ j ↦ j.elim0
  }⟩

/-! ### Helper lemma for sign-invariance on connected lifted sets -/

private theorem signInvariantPoly_of_no_roots {i : ℕ} {p : MvPolynomial (Fin (i + 1)) ℝ}
    {E : Set (Fin (i + 1) → ℝ)} (hE : IsPreconnected E)
    (hno : ∀ x ∈ E, MvPolynomial.eval x p ≠ 0) : SignInvariantPoly p E :=
  signInvariantPoly_iff.mpr (hE.signInvariant (MvPolynomial.continuous_eval p).continuousOn hno)

private theorem exists_projRoot_of_eval_eq_zero {i : ℕ} {R : Set (Fin i → ℝ)}
    {p : MvPolynomial (Fin (i + 1)) ℝ} (D : ProjDelineation p R) {r : R} {y : ℝ}
    (heval : MvPolynomial.eval (Fin.snoc r.1 y) p = 0) :
    ∃ j : Fin D.count, D.root j r = (y : OnePoint ℝ) := by
  have hroot : (fiberPoly p r.1).IsRoot y := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
  have hproj : IsProjRoot (degLast p) (fiberPoly p r.1) (y : OnePoint ℝ) :=
    (isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1) y).mpr hroot
  exact (D.isProjRoot_iff r (y : OnePoint ℝ)).mp hproj

/-! ### Theorem 4.1 (`thm:invariant:pdel`): Projective Root "Ordering" for Sign Invariance -/

/-- **Theorem 4.1 (`thm:invariant:pdel`), Clause 1** (`main.tex:775-779`):
sign-invariance of a projectively delineable polynomial `p` on the bounded sector
`R × (θ_ℓ, θ_u)` from cyclic ordering against `θ_ℓ` and `θ_u` at a sample `s ∈ R`. -/
theorem signInvariant_sectorBetween_of_projectivelyDelineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R) (s : R)
    {p p_l p_u : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    {θ_l θ_u : R → ℝ} (hθl : IsRealRootFn p_l R θ_l) (hθu : IsRealRootFn p_u R θ_u)
    (hlt : ∀ r : R, θ_l r < θ_u r)
    (hord : ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
      (∀ r : R, θ r = (θ_l r : OnePoint ℝ)) ∨
      (∀ r : R, θ r = (θ_u r : OnePoint ℝ)) ∨
      ((∀ r : R, (θ_l r : OnePoint ℝ) ≠ θ r ∧ θ r ≠ (θ_u r : OnePoint ℝ)) ∧
        CyclicOrder3 (θ_l s : OnePoint ℝ) (θ_u s : OnePoint ℝ) (θ s))) :
    SignInvariantPoly p (sectorBetween R θ_l θ_u) := by
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  have hconn := isConnected_sectorBetween hR hθl.continuous hθu.continuous hlt
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_sectorBetween.mp hx with ⟨r, y, hly, hyu, rfl⟩
  obtain ⟨j, hj⟩ := exists_projRoot_of_eval_eq_zero D heval
  rcases hord (D.root j) (isProjRootFn_iff.mpr ⟨D, j, rfl⟩) with heql | hequ | ⟨hne, hcyc⟩
  · have := OnePoint.coe_eq_coe.mp (hj.symm.trans (heql r))
    linarith
  · have := OnePoint.coe_eq_coe.mp (hj.symm.trans (hequ r))
    linarith
  · have hcyc_r : CyclicOrder3 (θ_l r : OnePoint ℝ) (θ_u r : OnePoint ℝ) (D.root j r) :=
      cyclicOrder3_forall_of_sample hR.isPreconnected
        (OnePoint.continuous_coe.comp hθl.continuous)
        (OnePoint.continuous_coe.comp hθu.continuous)
        (D.continuous_root j)
        (fun r' h ↦ (hlt r').ne (OnePoint.coe_eq_coe.mp h))
        (fun r' ↦ (hne r').1)
        (fun r' ↦ (hne r').2.symm)
        hcyc r
    rw [hj] at hcyc_r
    have hcontra : CyclicOrder3 (θ_l r : OnePoint ℝ) (y : OnePoint ℝ) (θ_u r : OnePoint ℝ) :=
      (cyclicOrder3_coe_coe_coe (θ_l r) y (θ_u r)).mpr (.inl ⟨hly, hyu⟩)
    exact hcontra.asymm hcyc_r

/-- **Theorem 4.1 (`thm:invariant:pdel`), Clause 2** (`main.tex:780-783`):
sign-invariance of a projectively delineable polynomial `p` on the lower-unbounded sector
`R × (-∞, θ_u)` from cyclic ordering against `∞` and `θ_u` at a sample `s ∈ R`. -/
theorem signInvariant_sectorBelow_of_projectivelyDelineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R) (s : R)
    {p p_u : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    {θ_u : R → ℝ} (hθu : IsRealRootFn p_u R θ_u)
    (hord : ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
      (∀ r : R, θ r = (θ_u r : OnePoint ℝ)) ∨
      ((∀ r : R, (∞ : OnePoint ℝ) ≠ θ r ∧ θ r ≠ (θ_u r : OnePoint ℝ)) ∧
        CyclicOrder3 ∞ (θ_u s : OnePoint ℝ) (θ s))) :
    SignInvariantPoly p (sectorBelow R θ_u) := by
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  have hconn := isConnected_sectorBelow hR hθu.continuous
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_sectorBelow.mp hx with ⟨r, y, hyu, rfl⟩
  obtain ⟨j, hj⟩ := exists_projRoot_of_eval_eq_zero D heval
  rcases hord (D.root j) (isProjRootFn_iff.mpr ⟨D, j, rfl⟩) with hequ | ⟨hne, hcyc⟩
  · have := OnePoint.coe_eq_coe.mp (hj.symm.trans (hequ r))
    linarith
  · have hcyc_r : CyclicOrder3 ∞ (θ_u r : OnePoint ℝ) (D.root j r) :=
      cyclicOrder3_forall_of_sample hR.isPreconnected
        continuous_const
        (OnePoint.continuous_coe.comp hθu.continuous)
        (D.continuous_root j)
        (fun r' h ↦ OnePoint.coe_ne_infty (θ_u r') h.symm)
        (fun r' ↦ (hne r').1)
        (fun r' ↦ (hne r').2.symm)
        hcyc r
    rw [hj] at hcyc_r
    have hcontra : CyclicOrder3 ∞ (y : OnePoint ℝ) (θ_u r : OnePoint ℝ) :=
      (cyclicOrder3_infty_coe_coe y (θ_u r)).mpr hyu
    exact hcontra.asymm hcyc_r

/-- **Theorem 4.1 (`thm:invariant:pdel`), Clause 3** (`main.tex:784-787`):
sign-invariance of a projectively delineable polynomial `p` on the upper-unbounded sector
`R × (θ_ℓ, +∞)` from cyclic ordering against `θ_ℓ` and `∞` at a sample `s ∈ R`. -/
theorem signInvariant_sectorAbove_of_projectivelyDelineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R) (s : R)
    {p p_l : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    {θ_l : R → ℝ} (hθl : IsRealRootFn p_l R θ_l)
    (hord : ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
      (∀ r : R, θ r = (θ_l r : OnePoint ℝ)) ∨
      ((∀ r : R, (θ_l r : OnePoint ℝ) ≠ θ r ∧ θ r ≠ ∞) ∧
        CyclicOrder3 (θ s) (θ_l s : OnePoint ℝ) ∞)) :
    SignInvariantPoly p (sectorAbove R θ_l) := by
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  have hconn := isConnected_sectorAbove hR hθl.continuous
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_sectorAbove.mp hx with ⟨r, y, hly, rfl⟩
  obtain ⟨j, hj⟩ := exists_projRoot_of_eval_eq_zero D heval
  rcases hord (D.root j) (isProjRootFn_iff.mpr ⟨D, j, rfl⟩) with heql | ⟨hne, hcyc⟩
  · have := OnePoint.coe_eq_coe.mp (hj.symm.trans (heql r))
    linarith
  · have hcyc_r : CyclicOrder3 (D.root j r) (θ_l r : OnePoint ℝ) ∞ :=
      cyclicOrder3_forall_of_sample hR.isPreconnected
        (D.continuous_root j)
        (OnePoint.continuous_coe.comp hθl.continuous)
        continuous_const
        (fun r' ↦ (hne r').1.symm)
        (fun r' ↦ (hne r').2)
        (fun r' ↦ OnePoint.coe_ne_infty (θ_l r'))
        hcyc r
    rw [hj] at hcyc_r
    have hcontra : CyclicOrder3 (y : OnePoint ℝ) ∞ (θ_l r : OnePoint ℝ) :=
      (cyclicOrder3_coe_infty_coe y (θ_l r)).mpr hly
    exact hcontra.asymm hcyc_r

/-- **Theorem 4.1 (`thm:invariant:pdel`), Clause 4** (`main.tex:788-791`):
sign-invariance of a projectively delineable polynomial `p` on the section `R × θ_ℓ`. -/
theorem signInvariant_sectionGraph_of_projectivelyDelineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p p_l : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    {θ_l : R → ℝ} (hθl : IsRealRootFn p_l R θ_l)
    (hord : ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
      (∀ r : R, θ r ≠ (θ_l r : OnePoint ℝ)) ∨ (∀ r : R, θ r = (θ_l r : OnePoint ℝ))) :
    SignInvariantPoly p (sectionGraph R θ_l) := by
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  by_cases hex : ∃ j : Fin D.count, ∀ r : R, D.root j r = (θ_l r : OnePoint ℝ)
  · obtain ⟨j, hj⟩ := hex
    refine signInvariantPoly_iff.mpr (TauCeti.signInvariant_def.mpr fun x hx y hy ↦ ?_)
    rcases mem_sectionGraph.mp hx with ⟨rx, rfl⟩
    rcases mem_sectionGraph.mp hy with ⟨ry, rfl⟩
    have hx0 : MvPolynomial.eval (Fin.snoc rx.1 (θ_l rx)) p = 0 := by
      rw [← eval_fiberPoly]
      exact (isProjRoot_coe_iff (natDegree_fiberPoly_le p rx.1) (θ_l rx)).mp
        ((D.isProjRoot_iff rx _).mpr ⟨j, hj rx⟩)
    have hy0 : MvPolynomial.eval (Fin.snoc ry.1 (θ_l ry)) p = 0 := by
      rw [← eval_fiberPoly]
      exact (isProjRoot_coe_iff (natDegree_fiberPoly_le p ry.1) (θ_l ry)).mp
        ((D.isProjRoot_iff ry _).mpr ⟨j, hj ry⟩)
    rw [hx0, hy0]
  · push Not at hex
    have hconn := isConnected_sectionGraph hR hθl.continuous
    refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
    intro x hx heval
    rcases mem_sectionGraph.mp hx with ⟨r, rfl⟩
    have hroot : (fiberPoly p r.1).IsRoot (θ_l r) := by
      rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
    have hproj : IsProjRoot (degLast p) (fiberPoly p r.1) (θ_l r : OnePoint ℝ) :=
      (isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1) (θ_l r)).mpr hroot
    obtain ⟨j, hj⟩ := (D.isProjRoot_iff r _).mp hproj
    rcases hord (D.root j) (isProjRootFn_iff.mpr ⟨D, j, rfl⟩) with hne | heq
    · exact hne r hj
    · obtain ⟨r', hr'⟩ := hex j
      exact hr' (heq r')

/-- **Theorem 4.1 (`thm:invariant:pdel`), Clause 5** (`main.tex:792`):
if a projectively delineable polynomial `p` has no projective root function on `R`, then `p`
is sign-invariant on `R × ℝ`. -/
theorem signInvariant_cylinderSet_of_projectivelyDelineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hpdel : IsProjectivelyDelineable p R)
    (hno : ∀ θ : R → OnePoint ℝ, ¬IsProjRootFn p R θ) :
    SignInvariantPoly p (cylinderSet R) := by
  obtain ⟨D⟩ := isProjectivelyDelineable_iff.mp hpdel
  have hconn := isConnected_cylinderSet hR
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_cylinderSet.mp hx with ⟨r, y, rfl⟩
  have hroot : (fiberPoly p r.1).IsRoot y := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
  have hproj : IsProjRoot (degLast p) (fiberPoly p r.1) (y : OnePoint ℝ) :=
    (isProjRoot_coe_iff (natDegree_fiberPoly_le p r.1) y).mpr hroot
  obtain ⟨j, _⟩ := (D.isProjRoot_iff r _).mp hproj
  exact hno (D.root j) (isProjRootFn_iff.mpr ⟨D, j, rfl⟩)

/-! ### Theorem 2.3 (`thm:invariant`): Classical Root Ordering for Sign Invariance -/

/-- **Theorem 2.3 (`thm:invariant`), Clause 1** [Nalbach et al. 2024] (`main.tex:491`):
classical root ordering for sign-invariance on `R × (θ_ℓ, θ_u)`. -/
theorem signInvariant_sectorBetween_of_delineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p p_l p_u : MvPolynomial (Fin (i + 1)) ℝ}
    (hdel : IsDelineable p R)
    {θ_l θ_u : R → ℝ} (hθl : IsRealRootFn p_l R θ_l) (hθu : IsRealRootFn p_u R θ_u)
    (hlt : ∀ r : R, θ_l r < θ_u r)
    (hord : ∀ θ : R → ℝ, IsRealRootFn p R θ →
      (∀ r : R, θ r < θ_l r) ∨ (∀ r : R, θ r = θ_l r) ∨
      (∀ r : R, θ_u r < θ r) ∨ (∀ r : R, θ_u r = θ r)) :
    SignInvariantPoly p (sectorBetween R θ_l θ_u) := by
  obtain ⟨D⟩ := isDelineable_iff.mp hdel
  have hconn := isConnected_sectorBetween hR hθl.continuous hθu.continuous hlt
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_sectorBetween.mp hx with ⟨r, y, hly, hyu, rfl⟩
  have hroot : (fiberPoly p r.1).IsRoot y := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
  obtain ⟨j, hj⟩ := (D.isRoot_iff r y).mp hroot
  rcases hord (D.root j) (isRealRootFn_iff.mpr ⟨D, j, rfl⟩) with h | h | h | h
  · linarith [h r]
  · linarith [h r]
  · linarith [h r]
  · linarith [h r]

/-- **Theorem 2.3 (`thm:invariant`), Clause 2** (`main.tex:492`):
classical root ordering for sign-invariance on `R × (-∞, θ_u)`. -/
theorem signInvariant_sectorBelow_of_delineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p p_u : MvPolynomial (Fin (i + 1)) ℝ}
    (hdel : IsDelineable p R)
    {θ_u : R → ℝ} (hθu : IsRealRootFn p_u R θ_u)
    (hord : ∀ θ : R → ℝ, IsRealRootFn p R θ →
      (∀ r : R, θ_u r < θ r) ∨ (∀ r : R, θ_u r = θ r)) :
    SignInvariantPoly p (sectorBelow R θ_u) := by
  obtain ⟨D⟩ := isDelineable_iff.mp hdel
  have hconn := isConnected_sectorBelow hR hθu.continuous
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_sectorBelow.mp hx with ⟨r, y, hyu, rfl⟩
  have hroot : (fiberPoly p r.1).IsRoot y := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
  obtain ⟨j, hj⟩ := (D.isRoot_iff r y).mp hroot
  rcases hord (D.root j) (isRealRootFn_iff.mpr ⟨D, j, rfl⟩) with h | h
  · linarith [h r]
  · linarith [h r]

/-- **Theorem 2.3 (`thm:invariant`), Clause 3** (`main.tex:493`):
classical root ordering for sign-invariance on `R × (θ_ℓ, +∞)`. -/
theorem signInvariant_sectorAbove_of_delineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p p_l : MvPolynomial (Fin (i + 1)) ℝ}
    (hdel : IsDelineable p R)
    {θ_l : R → ℝ} (hθl : IsRealRootFn p_l R θ_l)
    (hord : ∀ θ : R → ℝ, IsRealRootFn p R θ →
      (∀ r : R, θ r < θ_l r) ∨ (∀ r : R, θ r = θ_l r)) :
    SignInvariantPoly p (sectorAbove R θ_l) := by
  obtain ⟨D⟩ := isDelineable_iff.mp hdel
  have hconn := isConnected_sectorAbove hR hθl.continuous
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_sectorAbove.mp hx with ⟨r, y, hly, rfl⟩
  have hroot : (fiberPoly p r.1).IsRoot y := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
  obtain ⟨j, hj⟩ := (D.isRoot_iff r y).mp hroot
  rcases hord (D.root j) (isRealRootFn_iff.mpr ⟨D, j, rfl⟩) with h | h
  · linarith [h r]
  · linarith [h r]

/-- **Theorem 2.3 (`thm:invariant`), Clause 4** (`main.tex:494`):
classical root ordering for sign-invariance on `R × θ_ℓ`. -/
theorem signInvariant_sectionGraph_of_delineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p p_l : MvPolynomial (Fin (i + 1)) ℝ}
    (hdel : IsDelineable p R)
    {θ_l : R → ℝ} (hθl : IsRealRootFn p_l R θ_l)
    (hord : ∀ θ : R → ℝ, IsRealRootFn p R θ →
      (∀ r : R, θ r < θ_l r) ∨ (∀ r : R, θ_l r < θ r) ∨ (∀ r : R, θ r = θ_l r)) :
    SignInvariantPoly p (sectionGraph R θ_l) := by
  obtain ⟨D⟩ := isDelineable_iff.mp hdel
  by_cases hex : ∃ j : Fin D.count, ∀ r : R, D.root j r = θ_l r
  · obtain ⟨j, hj⟩ := hex
    refine signInvariantPoly_iff.mpr (TauCeti.signInvariant_def.mpr fun x hx y hy ↦ ?_)
    rcases mem_sectionGraph.mp hx with ⟨rx, rfl⟩
    rcases mem_sectionGraph.mp hy with ⟨ry, rfl⟩
    have hx0 : MvPolynomial.eval (Fin.snoc rx.1 (θ_l rx)) p = 0 := by
      rw [← eval_fiberPoly]
      exact (D.isRoot_iff rx (θ_l rx)).mpr ⟨j, hj rx⟩
    have hy0 : MvPolynomial.eval (Fin.snoc ry.1 (θ_l ry)) p = 0 := by
      rw [← eval_fiberPoly]
      exact (D.isRoot_iff ry (θ_l ry)).mpr ⟨j, hj ry⟩
    rw [hx0, hy0]
  · push Not at hex
    have hconn := isConnected_sectionGraph hR hθl.continuous
    refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
    intro x hx heval
    rcases mem_sectionGraph.mp hx with ⟨r, rfl⟩
    have hroot : (fiberPoly p r.1).IsRoot (θ_l r) := by
      rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
    obtain ⟨j, hj⟩ := (D.isRoot_iff r (θ_l r)).mp hroot
    rcases hord (D.root j) (isRealRootFn_iff.mpr ⟨D, j, rfl⟩) with h | h | h
    · linarith [h r]
    · linarith [h r]
    · obtain ⟨r', hr'⟩ := hex j
      exact hr' (h r')

/-- **Theorem 2.3 (`thm:invariant`), Clause 5** (`main.tex:495`):
if a delineable polynomial `p` has no real root function on `R`, then `p` is sign-invariant on
`R × ℝ`. -/
theorem signInvariant_cylinderSet_of_delineable {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p : MvPolynomial (Fin (i + 1)) ℝ}
    (hdel : IsDelineable p R)
    (hno : ∀ θ : R → ℝ, ¬IsRealRootFn p R θ) :
    SignInvariantPoly p (cylinderSet R) := by
  obtain ⟨D⟩ := isDelineable_iff.mp hdel
  have hconn := isConnected_cylinderSet hR
  refine signInvariantPoly_of_no_roots hconn.isPreconnected ?_
  intro x hx heval
  rcases mem_cylinderSet.mp hx with ⟨r, y, rfl⟩
  have hroot : (fiberPoly p r.1).IsRoot y := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]; exact heval
  obtain ⟨j, _⟩ := (D.isRoot_iff r y).mp hroot
  exact hno (D.root j) (isRealRootFn_iff.mpr ⟨D, j, rfl⟩)

end Papers.arxiv_2508_00512
