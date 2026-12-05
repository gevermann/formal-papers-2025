module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Frédéric Meunier, Diego
   Moran Ramirez, "Geoffrion's theorem beyond finiteness and rationality", arXiv:2510.10966,
   https://arxiv.org/abs/2510.10966. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10966.Defs
public import Papers.arxiv_2510_10966.SlaterAndLocallyPolyhedral
public import Papers.arxiv_2510_10966.LocallyPolyhedralDimTwo
import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Strong Duality in Dimension ≤ 2 and with a Single Rational Constraint (`arXiv:2510.10966`)

This module formalizes the two main positive results of Santanu S. Dey, Frédéric Meunier, and
Diego A. Morán R., *Geoffrion's theorem beyond finiteness and rationality* (`arXiv:2510.10966`):

- In dimension $n \le 2$, for any subset $X \subseteq \mathbb{Z}^n$ with feasible master program,
  strong Lagrangian duality holds with respect to the closed convex-hull relaxation:
  $v^L = \bar v^\star$.
- In arbitrary dimension $n$ with a single rational linear constraint ($m = 1$) and any
  $X \subseteq \mathbb{Z}^n$ on which $\inf \{c \cdot x \mid x \in X\}$ is finite, strong
  Lagrangian duality holds for both convex-hull relaxations: $v^L = \bar v^\star = v^\star$.

All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10966.geoffrion_of_dim_le_two`:
  strong duality $v^L = \bar v^\star$ for $X \subseteq \mathbb{Z}^n$ when $n \le 2$ and the master
  program is feasible.
- `Papers.arxiv_2510_10966.geoffrion_of_rational_single_row`:
  strong duality $v^L = \bar v^\star = v^\star$ for $X \subseteq \mathbb{Z}^n$ with a single
  rational constraint and finite unconstrained infimum $\inf \{c \cdot x \mid x \in X\}$.

## Source correspondence

- Theorem 1.3 (`\label{thm:dim2}`, `main.tex:285-287`, proof `main.tex:364-366`):
  `Papers.arxiv_2510_10966.geoffrion_of_dim_le_two`.
- Theorem 1.4 (`\label{thm:rationa-constr}`, `main.tex:303-305`, proof `main.tex:372-394`):
  `Papers.arxiv_2510_10966.geoffrion_of_rational_single_row`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10966

open Matrix Set Topology

section Helpers

variable {m n : ℕ}

/-- The polyhedral set `{x | b ≤ A *ᵥ x}` is closed. -/
private lemma isClosed_halfspace_ge (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed {x : Fin n → ℝ | b ≤ A *ᵥ x} := by
  have hEq : {x : Fin n → ℝ | b ≤ A *ᵥ x} = ⋂ i : Fin m, {x : Fin n → ℝ | b i ≤ A i ⬝ᵥ x} := by
    ext x
    simp [Pi.le_def, mulVec]
  rw [hEq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (continuous_const.dotProduct continuous_id)

/-- The polyhedral set `{x | b ≤ A *ᵥ x}` is convex. -/
private lemma convex_halfspace_ge (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ {x : Fin n → ℝ | b ≤ A *ᵥ x} := by
  intro x hx y hy r s hr hs hrs i
  change b i ≤ (A *ᵥ (r • x + s • y)) i
  rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  calc
    b i = r * b i + s * b i := by linear_combination -(b i) * hrs
    _ ≤ r * (A *ᵥ x) i + s * (A *ᵥ y) i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) hr) (mul_le_mul_of_nonneg_left (hy i) hs)

/-- An `EReal` bounded above by every real number equals `⊥`. -/
private lemma ereal_eq_bot_of_forall_le {a : EReal} (h : ∀ M : ℝ, a ≤ (M : EReal)) :
    a = ⊥ := by
  cases a with
  | bot => rfl
  | top =>
    have h0 := h 0
    exact False.elim (EReal.coe_ne_top (0 : ℝ) (top_le_iff.mp h0))
  | coe r =>
    have hlt := EReal.coe_le_coe_iff.mp (h (r - 1))
    linarith

/-- An `EReal` bounded below by every real number equals `⊤`. -/
private lemma ereal_eq_top_of_forall_ge {a : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ a) :
    a = ⊤ := by
  cases a with
  | top => rfl
  | bot =>
    have h0 := h 0
    exact False.elim (EReal.coe_ne_bot (0 : ℝ) (le_bot_iff.mp h0))
  | coe r =>
    have hlt := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith

/-- If a nonempty set `S ⊆ Fin n → ℝ` has `vectorSpan ℝ S = ⊤`, then `affineSpan ℝ S = ⊤`. -/
private lemma affineSpan_eq_top_of_vectorSpan_eq_top {S : Set (Fin n → ℝ)}
    (hS : S.Nonempty) (hV : vectorSpan ℝ S = ⊤) : affineSpan ℝ S = ⊤ := by
  rcases hS with ⟨y₀, hy₀⟩
  have hy₀_L : y₀ ∈ affineSpan ℝ S := subset_affineSpan ℝ S hy₀
  rw [eq_top_iff]
  intro x _
  have hsub : x -ᵥ y₀ ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan, hV]
    trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hsub hy₀_L

/-- In `Fin n → ℝ`, the closure of a set coincides with its intrinsic closure. -/
private lemma closure_eq_intrinsicClosure (C : Set (Fin n → ℝ)) :
    closure C = intrinsicClosure ℝ C := by
  have hL_closed : IsClosed (affineSpan ℝ C : Set (Fin n → ℝ)) :=
    AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ C)
  have hsub : closure C ⊆ (affineSpan ℝ C : Set (Fin n → ℝ)) :=
    closure_minimal (subset_affineSpan ℝ C) hL_closed
  ext x
  rw [mem_intrinsicClosure]
  constructor
  · intro hx
    refine ⟨⟨x, hsub hx⟩, ?_, rfl⟩
    rw [mem_closure_iff]
    intro U hU hxU
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hV, rfl⟩
    rcases mem_closure_iff.mp hx V hV hxU with ⟨y, hyV, hyC⟩
    exact ⟨⟨y, subset_affineSpan ℝ C hyC⟩, hyV, hyC⟩
  · rintro ⟨⟨y, hyL⟩, hy, rfl⟩
    rw [mem_closure_iff]
    intro V hV hyV
    have hpre : IsOpen (((↑) : affineSpan ℝ C → Fin n → ℝ) ⁻¹' V) :=
      hV.preimage continuous_subtype_val
    rcases mem_closure_iff.mp hy _ hpre hyV with ⟨z, hzV, hzC⟩
    exact ⟨z.1, hzV, hzC⟩

/-- If `affineSpan ℝ S = ⊤`, then `intrinsicInterior ℝ S ⊆ interior S`. -/
private lemma intrinsicInterior_subset_interior_of_affineSpan_eq_top {S : Set (Fin n → ℝ)}
    (hL : affineSpan ℝ S = ⊤) : intrinsicInterior ℝ S ⊆ interior S := by
  intro y hy
  rcases mem_intrinsicInterior.mp hy with ⟨⟨y', hy'⟩, hy_int, rfl⟩
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hy_int
  rcases Filter.mem_comap.mp hy_int with ⟨U, hU_nhds, hU_sub⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset hU_nhds fun x hx ↦ ?_
  have hxL : x ∈ affineSpan ℝ S := by rw [hL]; trivial
  exact hU_sub (a := ⟨x, hxL⟩) hx

/-- Scaling `A` and `b` by a positive real scalar `s > 0` leaves `geoffrionVal`,
`closedGeoffrionVal`, and `lagrangianVal` unchanged. -/
private lemma vals_eq_of_smul_pos
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) {s : ℝ} (hs : 0 < s) :
    geoffrionVal (s • A) (s • b) c X = geoffrionVal A b c X ∧
      closedGeoffrionVal (s • A) (s • b) c X = closedGeoffrionVal A b c X ∧
      lagrangianVal (s • A) (s • b) c X = lagrangianVal A b c X := by
  have hle_iff : ∀ x : Fin n → ℝ, s • b ≤ (s • A) *ᵥ x ↔ b ≤ A *ᵥ x := by
    intro x
    constructor
    · intro h i
      have hi := h i
      rw [smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
      exact le_of_mul_le_mul_left hi hs
    · intro h i
      rw [smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h i) hs.le
  have hgeof_feas : geoffrionFeasible (s • A) (s • b) X = geoffrionFeasible A b X := by
    ext x
    simp [mem_geoffrionFeasible_iff, hle_iff]
  have hcl_feas : closedGeoffrionFeasible (s • A) (s • b) X = closedGeoffrionFeasible A b X := by
    ext x
    simp [mem_closedGeoffrionFeasible_iff, hle_iff]
  have hdual : ∀ lam : Fin m → ℝ, dualFun (s • A) (s • b) c X lam = dualFun A b c X (s • lam) := by
    intro lam
    simp only [dualFun_def]
    congr 2
    funext x
    have hdot : lam ⬝ᵥ (s • b - (s • A) *ᵥ x) = (s • lam) ⬝ᵥ (b - A *ᵥ x) := by
      rw [smul_mulVec, ← smul_sub, dotProduct_smul, smul_dotProduct]
    rw [hdot]
  have hlag_img :
      dualFun (s • A) (s • b) c X '' {lam : Fin m → ℝ | 0 ≤ lam} =
        dualFun A b c X '' {lam : Fin m → ℝ | 0 ≤ lam} := by
    ext z
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      refine ⟨s • lam, fun i ↦ mul_nonneg hs.le (hlam i), (hdual lam).symm⟩
    · rintro ⟨mu, hmu, rfl⟩
      refine ⟨s⁻¹ • mu, fun i ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hmu i), ?_⟩
      rw [hdual, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [geoffrionVal_def, hgeof_feas]
  · simp only [closedGeoffrionVal_def, hcl_feas]
  · simp only [lagrangianVal_def, hlag_img]

end Helpers

section DimTwo

/-- Strong Lagrangian duality in dimension $n \le 2$: for any subset $X \subseteq \mathbb{Z}^n$
whose master program is feasible, $v^L = \bar v^\star$. -/
theorem geoffrion_of_dim_le_two
    {m n : ℕ} (hn : n ≤ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (hX : X ⊆ intPoints (Fin n))
    (hfeas : (masterFeasible A b X).Nonempty) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X := by
  by_cases hopt : ∃ xStar : Fin n → ℝ, IsClosedGeoffrionOptimal A b c X xStar
  · exact geoffrion_of_locallyPolyhedral A b c X
      (isLocallyPolyhedral_closure_convexHull_of_le_two hn hX) hopt
  let Y : Set (Fin n → ℝ) := closedGeoffrionFeasible A b X
  have hY_ne : Y.Nonempty := hfeas.mono (masterFeasible_subset_closedGeoffrionFeasible A b X)
  have hY_closed : IsClosed Y := by
    have hEq : Y = closure (convexHull ℝ X) ∩ {x : Fin n → ℝ | b ≤ A *ᵥ x} := by
      ext x; simp [Y, mem_closedGeoffrionFeasible_iff]
    rw [hEq]
    exact isClosed_closure.inter (isClosed_halfspace_ge A b)
  have hY_conv : Convex ℝ Y := by
    have hEq : Y = closure (convexHull ℝ X) ∩ {x : Fin n → ℝ | b ≤ A *ᵥ x} := by
      ext x; simp [Y, mem_closedGeoffrionFeasible_iff]
    rw [hEq]
    exact (convex_convexHull ℝ X).closure.inter (convex_halfspace_ge A b)
  let V : Submodule ℝ (Fin n → ℝ) := vectorSpan ℝ Y
  have hd_le : Module.finrank ℝ V ≤ 2 := by
    calc
      Module.finrank ℝ V ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le V
      _ = n := Module.finrank_fin_fun ℝ
      _ ≤ 2 := hn
  rcases Nat.le_iff_lt_or_eq.mp hd_le with hd_lt | hd_two
  · rcases Nat.lt_succ_iff.mp hd_lt |> Nat.le_iff_lt_or_eq.mp with hd_lt1 | hd_one
    · have hd_zero : Module.finrank ℝ V = 0 := Nat.lt_one_iff.mp hd_lt1
      have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hd_zero
      rcases hY_ne with ⟨y₀, hy₀⟩
      have hsub : ∀ y ∈ Y, y = y₀ := by
        intro y hy
        have hmem : y -ᵥ y₀ ∈ V := vsub_mem_vectorSpan ℝ hy hy₀
        rw [hV_bot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hmem
        exact hmem
      exact False.elim (hopt ⟨y₀, isClosedGeoffrionOptimal_iff.mpr
        ⟨hy₀, fun y hy ↦ by rw [hsub y hy]⟩⟩)
    · let bV : Module.Basis (Fin 1) ℝ V := Module.finBasisOfFinrankEq ℝ V hd_one
      let v : V := bV 0
      have hv_span : ∀ w : V, ∃ t : ℝ, t • v = w := fun w ↦
        ⟨bV.repr w 0, by simpa [v] using bV.sum_repr w⟩
      rcases hY_ne with ⟨y₀, hy₀⟩
      let I : Set ℝ := {t : ℝ | y₀ + t • (v : Fin n → ℝ) ∈ Y}
      have h0_I : (0 : ℝ) ∈ I := by simpa [I] using hy₀
      have hI_closed : IsClosed I := by
        have hcont : Continuous (fun t : ℝ ↦ y₀ + t • (v : Fin n → ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact hY_closed.preimage hcont
      have hY_param : ∀ y ∈ Y, ∃ t ∈ I, y = y₀ + t • (v : Fin n → ℝ) := by
        intro y hy
        have hmem : y - y₀ ∈ V := by
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy hy₀
        rcases hv_span ⟨y - y₀, hmem⟩ with ⟨t, ht⟩
        have htv : t • (v : Fin n → ℝ) = y - y₀ := congrArg Subtype.val ht
        have hy_eq : y = y₀ + t • (v : Fin n → ℝ) := by
          rw [htv]
          abel
        exact ⟨t, by simpa [I, ← hy_eq] using hy, hy_eq⟩
      have hdot_param : ∀ t : ℝ, c ⬝ᵥ (y₀ + t • (v : Fin n → ℝ)) =
          c ⬝ᵥ y₀ + t * (c ⬝ᵥ (v : Fin n → ℝ)) := by
        intro t
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rcases lt_trichotomy (c ⬝ᵥ (v : Fin n → ℝ)) 0 with hneg | hzero | hpos
      · have hnot_bdd : ¬ BddAbove I := by
          intro hbdd
          have hs_mem : sSup I ∈ I := hI_closed.csSup_mem ⟨0, h0_I⟩ hbdd
          refine hopt ⟨y₀ + sSup I • (v : Fin n → ℝ), isClosedGeoffrionOptimal_iff.mpr ⟨hs_mem, ?_⟩⟩
          intro y hy
          rcases hY_param y hy with ⟨t, ht, rfl⟩
          rw [hdot_param, hdot_param]
          have hts : t ≤ sSup I := le_csSup hbdd ht
          nlinarith
        have hbot : closedGeoffrionVal A b c X = ⊥ := by
          refine ereal_eq_bot_of_forall_le fun M ↦ ?_
          rcases not_bddAbove_iff.mp hnot_bdd ((M - c ⬝ᵥ y₀) / (c ⬝ᵥ (v : Fin n → ℝ))) with
            ⟨t, ht, hlt⟩
          have hmul : t * (c ⬝ᵥ (v : Fin n → ℝ)) < M - c ⬝ᵥ y₀ := by
            have := (div_lt_iff_of_neg hneg).mp hlt
            linarith
          have hval_lt : c ⬝ᵥ (y₀ + t • (v : Fin n → ℝ)) < M := by
            rw [hdot_param]
            linarith
          have hle : closedGeoffrionVal A b c X ≤
              ((c ⬝ᵥ (y₀ + t • (v : Fin n → ℝ)) : ℝ) : EReal) := by
            rw [closedGeoffrionVal_def]
            exact sInf_le ⟨y₀ + t • (v : Fin n → ℝ), ht, rfl⟩
          exact hle.trans (EReal.coe_le_coe_iff.mpr hval_lt.le)
        exact lagrangianVal_eq_closedGeoffrionVal_of_eq_bot hbot
      · refine False.elim (hopt ⟨y₀, isClosedGeoffrionOptimal_iff.mpr ⟨hy₀, fun y hy ↦ ?_⟩⟩)
        rcases hY_param y hy with ⟨t, _, rfl⟩
        rw [hdot_param, hzero, mul_zero, add_zero]
      · have hnot_bdd : ¬ BddBelow I := by
          intro hbdd
          have hi_mem : sInf I ∈ I := hI_closed.csInf_mem ⟨0, h0_I⟩ hbdd
          refine hopt ⟨y₀ + sInf I • (v : Fin n → ℝ), isClosedGeoffrionOptimal_iff.mpr ⟨hi_mem, ?_⟩⟩
          intro y hy
          rcases hY_param y hy with ⟨t, ht, rfl⟩
          rw [hdot_param, hdot_param]
          have hti : sInf I ≤ t := csInf_le hbdd ht
          nlinarith
        have hbot : closedGeoffrionVal A b c X = ⊥ := by
          refine ereal_eq_bot_of_forall_le fun M ↦ ?_
          rcases not_bddBelow_iff.mp hnot_bdd ((M - c ⬝ᵥ y₀) / (c ⬝ᵥ (v : Fin n → ℝ))) with
            ⟨t, ht, hlt⟩
          have hmul : t * (c ⬝ᵥ (v : Fin n → ℝ)) < M - c ⬝ᵥ y₀ := by
            have := (lt_div_iff₀ hpos).mp hlt
            linarith
          have hval_lt : c ⬝ᵥ (y₀ + t • (v : Fin n → ℝ)) < M := by
            rw [hdot_param]
            linarith
          have hle : closedGeoffrionVal A b c X ≤
              ((c ⬝ᵥ (y₀ + t • (v : Fin n → ℝ)) : ℝ) : EReal) := by
            rw [closedGeoffrionVal_def]
            exact sInf_le ⟨y₀ + t • (v : Fin n → ℝ), ht, rfl⟩
          exact hle.trans (EReal.coe_le_coe_iff.mpr hval_lt.le)
        exact lagrangianVal_eq_closedGeoffrionVal_of_eq_bot hbot
  · have hV_top : V = ⊤ := by
      have hfin_eq : Module.finrank ℝ V = Module.finrank ℝ (Fin n → ℝ) := by
        have hle1 : Module.finrank ℝ V ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le V
        have hle2 : Module.finrank ℝ (Fin n → ℝ) ≤ 2 := by
          simpa [Module.finrank_fin_fun] using hn
        omega
      exact Submodule.eq_top_of_finrank_eq hfin_eq
    have hL_top : affineSpan ℝ Y = ⊤ := affineSpan_eq_top_of_vectorSpan_eq_top hY_ne hV_top
    rcases hY_ne.intrinsicInterior hY_conv with ⟨y₀, hy₀_ri⟩
    have hy₀_intY : y₀ ∈ interior Y :=
      intrinsicInterior_subset_interior_of_affineSpan_eq_top hL_top hy₀_ri
    have hy₀_Y : y₀ ∈ Y := interior_subset hy₀_intY
    have hy₀_A : b ≤ A *ᵥ y₀ := (mem_closedGeoffrionFeasible_iff.mp hy₀_Y).2
    have hY_sub : Y ⊆ closure (convexHull ℝ X) := fun _ hx ↦
      (mem_closedGeoffrionFeasible_iff.mp hx).1
    have hy₀_intC : y₀ ∈ interior (closure (convexHull ℝ X)) := interior_mono hY_sub hy₀_intY
    have hC_ne : (convexHull ℝ X).Nonempty := by
      rcases hfeas with ⟨x₀, hx₀⟩
      exact ⟨x₀, subset_convexHull ℝ X (mem_masterFeasible_iff.mp hx₀).1⟩
    rcases hC_ne.intrinsicInterior (convex_convexHull ℝ X) with ⟨z, hz_ri⟩
    have hcont : Continuous (fun ε : ℝ ↦ y₀ + ε • (y₀ - z)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : closure (convexHull ℝ X) ∈ 𝓝 (y₀ + (0 : ℝ) • (y₀ - z)) := by
      simpa using mem_interior_iff_mem_nhds.mp hy₀_intC
    rcases Metric.eventually_nhds_iff.mp ((hcont.tendsto 0).eventually hnhds) with ⟨δ, hδ, hmem⟩
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ
    have hdist : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact half_lt_self hδ
    let w : Fin n → ℝ := y₀ + ε • (y₀ - z)
    have hw_cl : w ∈ intrinsicClosure ℝ (convexHull ℝ X) := by
      rw [← closure_eq_intrinsicClosure]
      exact hmem hdist
    have hseg : y₀ ∈ openSegment ℝ z w := by
      refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hε_pos (by linarith),
        div_pos zero_lt_one (by linarith), ?_, ?_⟩
      · field_simp [show (1 + ε) ≠ 0 by linarith]
        ring
      · ext j
        have hpos1 : (1 + ε) ≠ 0 := by linarith
        dsimp [w]
        field_simp [hpos1]
        ring
    have hC_conv : Convex ℝ (convexHull ℝ X) := convex_convexHull ℝ X
    have hy₀_riC : y₀ ∈ intrinsicInterior ℝ (convexHull ℝ X) :=
      hC_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hz_ri hw_cl hseg
    exact (geoffrion_of_slater A b c X ⟨y₀, hy₀_riC, hy₀_A⟩).1

end DimTwo

section RationalRow

/-- Extract a common positive natural denominator clearing a rational single-row system. -/
private lemma exists_int_scaling_of_rational_single_row {n : ℕ}
    {A : Matrix (Fin 1) (Fin n) ℝ} {b : Fin 1 → ℝ} (hrat : IsRationalSystem A b) :
    ∃ (D : ℕ) (aInt : Fin n → ℤ) (bInt : ℤ),
      0 < D ∧
      (∀ j : Fin n, (D : ℝ) * A 0 j = (aInt j : ℝ)) ∧
      (D : ℝ) * b 0 = (bInt : ℝ) := by
  obtain ⟨hA_rat, hb_rat⟩ := isRationalSystem_iff.mp hrat
  choose qA hqA using fun j : Fin n ↦ hA_rat 0 j
  obtain ⟨qb, hqb⟩ := hb_rat 0
  let D : ℕ := qb.den * ∏ j : Fin n, (qA j).den
  have hD_pos : 0 < D :=
    Nat.mul_pos qb.den_pos (Finset.prod_pos fun j _ ↦ (qA j).den_pos)
  have hdiv_b : qb.den ∣ D := Nat.dvd_mul_right qb.den _
  have hdiv_A : ∀ j : Fin n, (qA j).den ∣ D := fun j ↦
    dvd_trans (Finset.dvd_prod_of_mem (fun i : Fin n ↦ (qA i).den) (Finset.mem_univ j))
      (Nat.dvd_mul_left _ qb.den)
  have hclear : ∀ (q : ℚ), q.den ∣ D →
      (D : ℝ) * (q : ℝ) = ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℝ) := by
    intro q hdvd
    have hmul : (D / q.den) * q.den = D := Nat.div_mul_cancel hdvd
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    rw [hq_eq, Int.cast_mul, Int.cast_natCast]
    have hD_cast : (D : ℝ) = ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) := by
      exact_mod_cast hmul.symm
    rw [hD_cast]
    field_simp [hden_ne]
  refine ⟨D, fun j ↦ (qA j).num * ((D / (qA j).den : ℕ) : ℤ),
    qb.num * ((D / qb.den : ℕ) : ℤ), hD_pos, fun j ↦ ?_, ?_⟩
  · rw [hqA j]
    exact hclear (qA j) (hdiv_A j)
  · rw [hqb]
    exact hclear qb hdiv_b

/-- Strong Lagrangian duality for a single integer linear constraint when
$\inf \{c \cdot x \mid x \in X\}$ is finite. -/
private lemma geoffrion_of_int_single_row
    {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ) (b : Fin 1 → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (hX : X ⊆ intPoints (Fin n))
    (aInt : Fin n → ℤ) (bInt : ℤ)
    (hA : ∀ j : Fin n, A 0 j = (aInt j : ℝ)) (hb : b 0 = (bInt : ℝ))
    (hinf_ne_bot : sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' X) ≠ ⊥)
    (hinf_ne_top : sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' X) ≠ ⊤) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  lift sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' X) to ℝ
    using ⟨hinf_ne_top, hinf_ne_bot⟩ with ρ hρ
  have hρ_le : ∀ x ∈ X, ρ ≤ c ⬝ᵥ x := by
    intro x hx
    have hle : (ρ : EReal) ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
      rw [hρ]
      exact sInf_le ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  by_cases hstrict : ∃ x₀ ∈ X, (bInt : ℝ) < (A *ᵥ x₀) 0
  · rcases hstrict with ⟨x₀, hx₀, hlt⟩
    have hx₀_cl : x₀ ∈ closure (intrinsicInterior ℝ (convexHull ℝ X)) := by
      rw [(convex_convexHull ℝ X).closure_intrinsicInterior_eq_closure]
      exact subset_closure (subset_convexHull ℝ X hx₀)
    let U : Set (Fin n → ℝ) := {x : Fin n → ℝ | (bInt : ℝ) < A 0 ⬝ᵥ x}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_const.dotProduct continuous_id)
    have hx₀_U : x₀ ∈ U := hlt
    rcases mem_closure_iff.mp hx₀_cl U hU_open hx₀_U with ⟨z, hz_U, hz_ri⟩
    have hz_feas : b ≤ A *ᵥ z := by
      intro i
      rw [Fin.eq_zero i, hb]
      exact le_of_lt hz_U
    exact geoffrion_of_slater A b c X ⟨z, hz_ri, hz_feas⟩
  · push Not at hstrict
    have h1 := lagrangianVal_le_closedGeoffrionVal A b c X
    have h2 := closedGeoffrionVal_le_geoffrionVal A b c X
    have hdual_lower : ∀ t : ℝ, 0 ≤ t →
        min (geoffrionVal A b c X) ((ρ + t : ℝ) : EReal) ≤ lagrangianVal A b c X := by
      intro t ht
      let lam : Fin 1 → ℝ := fun _ ↦ t
      have hlam_nn : 0 ≤ lam := fun _ ↦ ht
      have hmin_le : min (geoffrionVal A b c X) ((ρ + t : ℝ) : EReal) ≤
          dualFun A b c X lam := by
        rw [dualFun_def]
        refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        choose z hz using mem_intPoints_iff.mp (hX hx)
        let k : ℤ := ∑ j : Fin n, aInt j * z j
        have hAx_eq : (A *ᵥ x) 0 = (k : ℝ) := by
          simp only [mulVec, dotProduct, k, Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hA j, hz j]
        have hk_le : k ≤ bInt := by
          have hreal : (k : ℝ) ≤ (bInt : ℝ) := hAx_eq ▸ hstrict x hx
          exact_mod_cast hreal
        rcases eq_or_lt_of_le hk_le with rfl | hk_lt
        · have hx_feas : b ≤ A *ᵥ x := by
            intro i
            rw [Fin.eq_zero i, hb, hAx_eq]
          have hx_geof : x ∈ geoffrionFeasible A b X :=
            mem_geoffrionFeasible_iff.mpr ⟨subset_convexHull ℝ X hx, hx_feas⟩
          have hzero : lam ⬝ᵥ (b - A *ᵥ x) = 0 := by
            simp [dotProduct, hb, hAx_eq]
          dsimp only
          rw [hzero, add_zero]
          refine (min_le_left _ _).trans ?_
          rw [geoffrionVal_def]
          exact sInf_le ⟨x, hx_geof, rfl⟩
        · have hk_sub : k ≤ bInt - 1 := Int.le_sub_one_of_lt hk_lt
          have hgap : (1 : ℝ) ≤ b 0 - (A *ᵥ x) 0 := by
            rw [hb, hAx_eq]
            have hreal : (k : ℝ) ≤ (bInt : ℝ) - 1 := by exact_mod_cast hk_sub
            linarith
          have hobj_ge : ρ + t ≤ c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) := by
            have hdot : lam ⬝ᵥ (b - A *ᵥ x) = t * (b 0 - (A *ᵥ x) 0) := by
              simp [dotProduct, lam]
            rw [hdot]
            have h1x : ρ ≤ c ⬝ᵥ x := hρ_le x hx
            nlinarith
          exact (min_le_right _ _).trans (EReal.coe_le_coe_iff.mpr hobj_ge)
      rw [lagrangianVal_def]
      exact hmin_le.trans (le_sSup ⟨lam, hlam_nn, rfl⟩)
    have hge : geoffrionVal A b c X ≤ lagrangianVal A b c X := by
      cases hval : geoffrionVal A b c X with
      | bot => exact bot_le
      | coe v =>
        let t : ℝ := max 0 (v - ρ)
        have ht : 0 ≤ t := le_max_left _ _
        have hv_le : (v : EReal) ≤ ((ρ + t : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have : v - ρ ≤ t := le_max_right _ _
          linarith
        have hstep := hdual_lower t ht
        rw [hval, min_eq_left hv_le] at hstep
        exact hstep
      | top =>
        have htop_lag : lagrangianVal A b c X = ⊤ := by
          refine ereal_eq_top_of_forall_ge fun M ↦ ?_
          let t : ℝ := max 0 (M - ρ)
          have ht : 0 ≤ t := le_max_left _ _
          have hM_le : (M : EReal) ≤ ((ρ + t : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff]
            have : M - ρ ≤ t := le_max_right _ _
            linarith
          have hstep := hdual_lower t ht
          rw [hval, min_top_left] at hstep
          exact hM_le.trans hstep
        rw [htop_lag]
    exact ⟨le_antisymm h1 (h2.trans hge), le_antisymm h2 (hge.trans h1)⟩

/-- Strong Lagrangian duality for a single rational constraint: if $X \subseteq \mathbb{Z}^n$,
the single linear constraint $A x \ge b$ has rational coefficients, and
$\inf \{c \cdot x \mid x \in X\}$ is finite, then $v^L = \bar v^\star = v^\star$. -/
theorem geoffrion_of_rational_single_row
    {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ) (b : Fin 1 → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ)) (hX : X ⊆ intPoints (Fin n))
    (hrat : IsRationalSystem A b)
    (hinf_ne_bot : sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' X) ≠ ⊥)
    (hinf_ne_top : sInf ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' X) ≠ ⊤) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  obtain ⟨D, aInt, bInt, hD_pos, hA_int, hb_int⟩ :=
    exists_int_scaling_of_rational_single_row hrat
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  obtain ⟨hgeof, hcl, hlag⟩ := vals_eq_of_smul_pos A b c X hD_real_pos
  have hA' : ∀ j : Fin n, ((D : ℝ) • A) 0 j = (aInt j : ℝ) := fun j ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using hA_int j
  have hb' : ((D : ℝ) • b) 0 = (bInt : ℝ) := by
    simpa [Pi.smul_apply, smul_eq_mul] using hb_int
  have hres := geoffrion_of_int_single_row ((D : ℝ) • A) ((D : ℝ) • b) c X hX
    aInt bInt hA' hb' hinf_ne_bot hinf_ne_top
  rw [hgeof, hcl, hlag] at hres
  exact hres

end RationalRow

end Papers.arxiv_2510_10966
