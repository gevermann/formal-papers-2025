module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Hozzová, Nikolaj Bjørner, "Synthesiz3
   This: an SMT-Based Approach for Synthesis with Uncomputable Symbols", arXiv:2504.16536,
   https://arxiv.org/abs/2504.16536. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16536.UniqueFunctions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Completeness: Proposition 4 (`prop:unique-euf-lra`)

This module proves completeness of the EUF + LRA unique-solution calculus `EufLraDerives`
(defined in `Papers.arxiv_2504_16536.UniqueFunctions`) over both the hyperreal ordered field
`Hyperreal` (`ℝ*`, matching the non-standard infinitesimal perturbation proof of Section 5.3,
lines 951–968 of `main.tex`) and the standard real field `ℝ`, together with the full
iff characterization **Proposition 4** (`proposition_4_euf_lra_unique`) and an unconditional
non-degenerate joint non-vacuity witness (`proposition_4_non_vacuity_witness`).

## Main results

* `proposition_4_hyperreal_completeness`: under Nelson–Oppen consistency and equality sharing, if
  `y` has no derivation in `EufLraDerives E B W`, there exists a single `Hyperreal` model
  `M : EUFLRAModel E W B Hyperreal.coeRingHom` in which `M.val y` differs from the evaluation of
  every computable term `s : CompTerm F ar`.
* `proposition_4_real_completeness`: under the same hypotheses, for every computable term
  `s : CompTerm F ar`, there exists a real model `M : EUFLRAModel E W B (OrderRingHom.id ℝ)` with
  `M.val y ≠ s.eval (RingHom.id ℝ) M.interp`.
* `proposition_4_euf_lra_unique`: full Proposition 4 combining finite saturation
  (`eufLraDerives_finite_saturation`), soundness over `ℝ` and `ℝ*`, and completeness over `ℝ` and
  `ℝ*`.
* `proposition_4_non_vacuity_witness`: unconditional non-degenerate instance of Proposition 4
  satisfying all hypotheses simultaneously with both a derivable node (`y = 2·g(a) + a`) and an
  unsolvable node (`u`).
-/

public section

namespace Papers.arxiv_2504_16536

open scoped BigOperators Hyperreal

/-! ### Step 1: Convexity Helpers and Generic Relative Interior Point -/

private theorem varBounds_satisfies_convex {V : Type*} {B : VarBounds V} {x z : V → ℝ}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : B.Satisfies x) (hz : B.Satisfies z) :
    B.Satisfies ((1 - t) • x + t • z) := by
  rw [VarBounds.satisfies_iff] at hx hz ⊢
  intro v
  obtain ⟨hxlo, hxhi⟩ := hx v
  obtain ⟨hzlo, hzhi⟩ := hz v
  refine ⟨?_, ?_⟩
  · cases hlo : B.lo v with
    | bot => exact bot_le
    | coe a =>
        rw [hlo, WithBot.coe_le_coe] at hxlo hzlo
        rw [WithBot.coe_le_coe]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
  · cases hhi : B.hi v with
    | top => exact le_top
    | coe b =>
        rw [hhi, WithTop.coe_le_coe] at hxhi hzhi
        rw [WithTop.coe_le_coe]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith

private theorem varBounds_strict_convex {V : Type*} {B : VarBounds V} {x z : V → ℝ}
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {v : V}
    (hx_lo : B.lo v < (x v : WithBot ℝ)) (hx_hi : (x v : WithTop ℝ) < B.hi v)
    (hz : B.Satisfies z) :
    B.lo v < (((1 - t) • x + t • z) v : WithBot ℝ) ∧
      (((1 - t) • x + t • z) v : WithTop ℝ) < B.hi v := by
  rw [VarBounds.satisfies_iff] at hz
  obtain ⟨hzlo, hzhi⟩ := hz v
  refine ⟨?_, ?_⟩
  · cases hlo : B.lo v with
    | bot => exact WithBot.bot_lt_coe _
    | coe a =>
        rw [hlo, WithBot.coe_lt_coe] at hx_lo
        rw [hlo, WithBot.coe_le_coe] at hzlo
        rw [WithBot.coe_lt_coe]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
  · cases hhi : B.hi v with
    | top => exact WithTop.coe_lt_top _
    | coe b =>
        rw [hhi, WithTop.coe_lt_coe] at hx_hi
        rw [hhi, WithTop.coe_le_coe] at hzhi
        rw [WithTop.coe_lt_coe]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith

private theorem varBounds_strict_midpoint {V : Type*} {B : VarBounds V} {x y : V → ℝ} {v : V}
    (hx : B.Satisfies x) (hy : B.Satisfies y) (hne : x v ≠ y v) :
    B.lo v < ((((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) v) : WithBot ℝ) ∧
      ((((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) v) : WithTop ℝ) < B.hi v := by
  rw [VarBounds.satisfies_iff] at hx hy
  obtain ⟨hxlo, hxhi⟩ := hx v
  obtain ⟨hylo, hyhi⟩ := hy v
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨?_, ?_⟩
    · cases hlo : B.lo v with
      | bot => exact WithBot.bot_lt_coe _
      | coe a =>
          rw [hlo, WithBot.coe_le_coe] at hxlo
          rw [WithBot.coe_lt_coe]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
    · cases hhi : B.hi v with
      | top => exact WithTop.coe_lt_top _
      | coe b =>
          rw [hhi, WithTop.coe_le_coe] at hyhi
          rw [WithTop.coe_lt_coe]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
  · refine ⟨?_, ?_⟩
    · cases hlo : B.lo v with
      | bot => exact WithBot.bot_lt_coe _
      | coe a =>
          rw [hlo, WithBot.coe_le_coe] at hylo
          rw [WithBot.coe_lt_coe]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
    · cases hhi : B.hi v with
      | top => exact WithTop.coe_lt_top _
      | coe b =>
          rw [hhi, WithTop.coe_le_coe] at hxhi
          rw [WithTop.coe_lt_coe]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith

/-- Any feasible polyhedron `W ∩ B` admits a relative-interior point strictly inside all non-fixed
variable bounds. -/
private theorem exists_relative_interior {V : Type*} [Finite V]
    (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀) :
    ∃ x ∈ W, B.Satisfies x ∧
      ∀ v : V, (¬ ∃ c : ℝ, IsFixed W B v c) →
        B.lo v < (x v : WithBot ℝ) ∧ (x v : WithTop ℝ) < B.hi v := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hind : ∀ s : Finset V,
      ∃ x ∈ W, B.Satisfies x ∧
        ∀ v ∈ s, (¬ ∃ c : ℝ, IsFixed W B v c) →
          B.lo v < (x v : WithBot ℝ) ∧ (x v : WithTop ℝ) < B.hi v := by
    intro s
    induction s using Finset.induction with
    | empty =>
        obtain ⟨x₀, hx₀W, hx₀B⟩ := hfeas
        exact ⟨x₀, hx₀W, hx₀B, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
    | @insert v s _ ih =>
        obtain ⟨x, hxW, hxB, hxint⟩ := ih
        by_cases hfix : ∃ c : ℝ, IsFixed W B v c
        · refine ⟨x, hxW, hxB, fun u hu hufix => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | hus
          · exact absurd hfix hufix
          · exact hxint u hus hufix
        · have hnot : ¬ IsFixed W B v (x v) := fun h => hfix ⟨x v, h⟩
          rw [isFixed_iff] at hnot
          push Not at hnot
          obtain ⟨y, hyW, hyB, hyne⟩ := hnot
          let x' : V → ℝ := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
          have hx'W : x' ∈ W := W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hyW)
          have hx'B : B.Satisfies x' :=
            varBounds_satisfies_convex (by norm_num) (by norm_num) hxB hyB
          refine ⟨x', hx'W, hx'B, fun u hu hufix => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | hus
          · have hEq : x' = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
              ext w; simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hEq]
            exact varBounds_strict_midpoint hxB hyB hyne.symm
          · obtain ⟨hlo, hhi⟩ := hxint u hus hufix
            exact varBounds_strict_convex (by norm_num) (by norm_num) hlo hhi hyB
  obtain ⟨x, hxW, hxB, hxint⟩ := hind Finset.univ
  exact ⟨x, hxW, hxB, fun v => hxint v (Finset.mem_univ v)⟩

/-- Any feasible polyhedron `W ∩ B` admits a generic relative-interior point separating every pair
of variables not semantically equated by `W ∩ B`. -/
private theorem exists_relative_interior_generic {V : Type*} [Finite V]
    (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀) :
    ∃ x ∈ W, B.Satisfies x ∧
      (∀ v : V, (¬ ∃ c : ℝ, IsFixed W B v c) →
        B.lo v < (x v : WithBot ℝ) ∧ (x v : WithTop ℝ) < B.hi v) ∧
      (∀ u v : V, x u = x v → ∀ y ∈ W, B.Satisfies y → y u = y v) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hind : ∀ S : Finset (V × V),
      ∃ x ∈ W, B.Satisfies x ∧
        (∀ v : V, (¬ ∃ c : ℝ, IsFixed W B v c) →
          B.lo v < (x v : WithBot ℝ) ∧ (x v : WithTop ℝ) < B.hi v) ∧
        (∀ p ∈ S, x p.1 = x p.2 → ∀ y ∈ W, B.Satisfies y → y p.1 = y p.2) := by
    intro S
    induction S using Finset.induction with
    | empty =>
        obtain ⟨x, hxW, hxB, hxint⟩ := exists_relative_interior W B hfeas
        exact ⟨x, hxW, hxB, hxint, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
    | @insert p S _ ih =>
        obtain ⟨x, hxW, hxB, hxint, hxsep⟩ := ih
        by_cases hAll : ∀ y ∈ W, B.Satisfies y → y p.1 = y p.2
        · refine ⟨x, hxW, hxB, hxint, fun q hq hqeq => ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact hAll
          · exact hxsep q hqS hqeq
        · by_cases hne : x p.1 ≠ x p.2
          · refine ⟨x, hxW, hxB, hxint, fun q hq hqeq => ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hqS
            · exact absurd hqeq hne
            · exact hxsep q hqS hqeq
          · push Not at hAll hne
            obtain ⟨z, hzW, hzB, hzne⟩ := hAll
            let bad : Finset ℝ :=
              S.image (fun q => (x q.1 - x q.2) / ((x q.1 - x q.2) - (z q.1 - z q.2)))
            have hinf : (Set.Ioo (0 : ℝ) 1 \ (bad : Set ℝ)).Infinite :=
              (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff bad.finite_toSet
            obtain ⟨t, ht_ioo, ht_not⟩ := hinf.nonempty
            let x' : V → ℝ := (1 - t) • x + t • z
            have hx'W : x' ∈ W := W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hzW)
            have hx'B : B.Satisfies x' :=
              varBounds_satisfies_convex (le_of_lt ht_ioo.1) (le_of_lt ht_ioo.2) hxB hzB
            refine ⟨x', hx'W, hx'B, fun v hv => ?_, fun q hq hqeq => ?_⟩
            · obtain ⟨hlo, hhi⟩ := hxint v hv
              exact varBounds_strict_convex ht_ioo.1 ht_ioo.2 hlo hhi hzB
            · rcases Finset.mem_insert.mp hq with hqp | hqS
              · exfalso
                rw [hqp] at hqeq
                simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hne] at hqeq
                have hzero : t * (z p.1 - z p.2) = 0 := by linarith
                rcases mul_eq_zero.mp hzero with ht0 | hz0
                · exact ne_of_gt ht_ioo.1 ht0
                · exact hzne (sub_eq_zero.mp hz0)
              · apply hxsep q hqS
                by_contra hqx
                have hdiff : x q.1 - x q.2 ≠ 0 := sub_ne_zero.mpr hqx
                simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hqeq
                have hlin : t * ((x q.1 - x q.2) - (z q.1 - z q.2)) = x q.1 - x q.2 := by
                  linarith
                have hden : (x q.1 - x q.2) - (z q.1 - z q.2) ≠ 0 := by
                  intro h0; rw [h0, mul_zero] at hlin; exact hdiff hlin.symm
                have ht_eq : t = (x q.1 - x q.2) / ((x q.1 - x q.2) - (z q.1 - z q.2)) :=
                  eq_div_of_mul_eq hden hlin
                exact ht_not (Finset.mem_coe.mpr
                  (Finset.mem_image.mpr ⟨q, hqS, ht_eq.symm⟩))
  obtain ⟨x, hxW, hxB, hxint, hxsep⟩ := hind Finset.univ
  exact ⟨x, hxW, hxB, hxint, fun u v huv => hxsep (u, v) (Finset.mem_univ (u, v)) huv⟩

/-! ### Step 2: Row-Dropping Invariance for Fixed Variables and Derivations -/

/-- If `v₀` is not fixed by `(W, B)`, then dropping the linear constraint on `v₀`
(`W ⊔ span {e_{v₀}}`) preserves every variable `w` fixed by `(W, B)`. -/
private theorem isFixed_sup_span_single {V : Type*} [Finite V] [DecidableEq V]
    {W : Submodule ℝ (V → ℝ)} {B : VarBounds V} {v₀ w : V} {c : ℝ}
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀)
    (hv₀ : ¬ ∃ d : ℝ, IsFixed W B v₀ d)
    (hfix : IsFixed W B w c) :
    IsFixed (W ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ)}) B w c := by
  have hw_ne : w ≠ v₀ := fun h => hv₀ ⟨c, h ▸ hfix⟩
  obtain ⟨x, hxW, hxB, hxint⟩ := exists_relative_interior W B hfeas
  obtain ⟨hxlo, hxhi⟩ := hxint v₀ hv₀
  have hxw : x w = c := (isFixed_iff _ _ _ _).mp hfix x hxW hxB
  rw [isFixed_iff]
  intro z hzW hzB
  rw [Submodule.mem_sup] at hzW
  obtain ⟨z₀, hz₀W, e, heSpan, rfl⟩ := hzW
  rw [Submodule.mem_span_singleton] at heSpan
  obtain ⟨r, rfl⟩ := heSpan
  let dlo : ℝ := match B.lo v₀ with | ⊥ => 1 | (a : ℝ) => x v₀ - a
  let dhi : ℝ := match B.hi v₀ with | ⊤ => 1 | (b : ℝ) => b - x v₀
  have hdlo_pos : 0 < dlo := by
    dsimp only [dlo]
    cases hlo : B.lo v₀ with
    | bot => norm_num
    | coe a => rw [hlo, WithBot.coe_lt_coe] at hxlo; linarith
  have hdhi_pos : 0 < dhi := by
    dsimp only [dhi]
    cases hhi : B.hi v₀ with
    | top => norm_num
    | coe b => rw [hhi, WithTop.coe_lt_coe] at hxhi; linarith
  let δ : ℝ := min dlo dhi
  have hδ_pos : 0 < δ := lt_min hdlo_pos hdhi_pos
  let t : ℝ := min 1 (δ / (|z₀ v₀ - x v₀| + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_bound : t * |z₀ v₀ - x v₀| ≤ δ := by
    have h1 : t ≤ δ / (|z₀ v₀ - x v₀| + 1) := min_le_right _ _
    have hden : 0 < |z₀ v₀ - x v₀| + 1 := by positivity
    calc
      t * |z₀ v₀ - x v₀| ≤ (δ / (|z₀ v₀ - x v₀| + 1)) * |z₀ v₀ - x v₀| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (δ / (|z₀ v₀ - x v₀| + 1)) * (|z₀ v₀ - x v₀| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hδ_pos) (le_of_lt hden))
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hden)
  let p : V → ℝ := (1 - t) • x + t • z₀
  have hpW : p ∈ W := W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hz₀W)
  have hpB : B.Satisfies p := by
    rw [VarBounds.satisfies_iff] at hxB hzB ⊢
    intro u
    by_cases hu : u = v₀
    · subst hu
      have hp_eq : p u = x u + t * (z₀ u - x u) := by
        simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have habs : |t * (z₀ u - x u)| ≤ δ := by
        rw [abs_mul, abs_of_pos ht_pos]; exact ht_bound
      obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
      refine ⟨?_, ?_⟩
      · cases hlo : B.lo u with
        | bot => exact bot_le
        | coe a =>
            rw [WithBot.coe_le_coe, hp_eq]
            have hle : δ ≤ x u - a := by simp [δ, dlo, hlo]
            linarith
      · cases hhi : B.hi u with
        | top => exact le_top
        | coe b =>
            rw [WithTop.coe_le_coe, hp_eq]
            have hle : δ ≤ b - x u := by simp [δ, dhi, hhi]
            linarith
    · have hz₀_eq : z₀ u = (z₀ + r • Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ)) u := by
        simp [Pi.single_eq_of_ne hu]
      obtain ⟨hxlo_u, hxhi_u⟩ := hxB u
      obtain ⟨hzlo_u, hzhi_u⟩ := hzB u
      rw [← hz₀_eq] at hzlo_u hzhi_u
      refine ⟨?_, ?_⟩
      · cases hlo : B.lo u with
        | bot => exact bot_le
        | coe a =>
            rw [hlo, WithBot.coe_le_coe] at hxlo_u hzlo_u
            rw [WithBot.coe_le_coe]
            simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith
      · cases hhi : B.hi u with
        | top => exact le_top
        | coe b =>
            rw [hhi, WithTop.coe_le_coe] at hxhi_u hzhi_u
            rw [WithTop.coe_le_coe]
            simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith
  have hpw : p w = c := (isFixed_iff _ _ _ _).mp hfix p hpW hpB
  simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxw] at hpw
  have hz₀w : z₀ w = c := by nlinarith
  simp [Pi.single_eq_of_ne hw_ne, hz₀w]

/-- Dropping any unsolved variable `v₀` (`∀ t, ¬ EufLraDerives E B W v₀ t`) preserves every
existing derivation in `EufLraDerives E B W`. -/
private theorem eufLraDerives_sup_span_single {F V : Type*} {ar : F → ℕ}
    [Fintype V] [DecidableEq V]
    {E : EUFGraph F ar V} {B : VarBounds V} {W : Submodule ℝ (V → ℝ)}
    {v₀ w : V} {s : CompTerm F ar}
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀)
    (hv₀ : ∀ t : CompTerm F ar, ¬ EufLraDerives E B W v₀ t)
    (hder : EufLraDerives E B W w s) :
    EufLraDerives E B (W ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ)}) w s := by
  induction hder with
  | rep hrep => exact EufLraDerives.rep hrep
  | fixed hfix =>
      have hv₀_not_fix : ¬ ∃ d : ℝ, IsFixed _ B v₀ d :=
        fun ⟨d, hd⟩ => hv₀ (CompTerm.const d) (EufLraDerives.fixed hd)
      exact EufLraDerives.fixed (isFixed_sup_span_single hfeas hv₀_not_fix hfix)
  | cong f args s heq happ _ ih =>
      exact EufLraDerives.cong f args s heq happ (fun i => ih i hfeas hv₀)
  | @gauss W₁ w₁ a s₁ ha_self hrow hargs ih =>
      have hw₁_ne : w₁ ≠ v₀ := fun h =>
        hv₀ (CompTerm.linComb a s₁) (h ▸ EufLraDerives.gauss a s₁ ha_self hrow hargs)
      have ha_v₀ : a v₀ = 0 := by
        by_contra hne
        exact hv₀ (s₁ v₀) (eufLraDerives_mono le_sup_left (hargs v₀ hne))
      have hrow' : ∀ x ∈ W₁ ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ)},
          x w₁ = ∑ u, a u * x u := by
        intro x hx
        rw [Submodule.mem_sup] at hx
        obtain ⟨x₁, hx₁W, e, heSpan, rfl⟩ := hx
        rw [Submodule.mem_span_singleton] at heSpan
        obtain ⟨r, rfl⟩ := heSpan
        have hsum_single : ∑ u, a u * (r • Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ)) u = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hu : u = v₀
          · subst hu; simp [ha_v₀]
          · simp [Pi.single_eq_of_ne hu]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hsum_single, add_zero]
        rw [Pi.smul_apply, Pi.single_eq_of_ne hw₁_ne, smul_zero, add_zero]
        exact hrow x₁ hx₁W
      have hfeas' : ∃ x₀ ∈ W₁ ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) w₁ (1 : ℝ)},
          B.Satisfies x₀ := by
        obtain ⟨x₀, hx₀W, hx₀B⟩ := hfeas
        exact ⟨x₀, Submodule.mem_sup_left hx₀W, hx₀B⟩
      have hv₀' : ∀ t,
          ¬ EufLraDerives E B
              (W₁ ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) w₁ (1 : ℝ)}) v₀ t :=
        fun t ht => hv₀ t (eufLraDerives_mono le_sup_left ht)
      refine EufLraDerives.gauss a s₁ ha_self hrow' fun u hu => ?_
      rw [sup_right_comm]
      exact ih u hu hfeas' hv₀'

/-! ### Step 3: Linear Functional Extraction and Generic Perturbation Direction -/

/-- If `x v₀` vanishes on `W ∩ { d | ∀ w ∈ S, d w = 0 }`, then on `W` the coordinate `x v₀` is a
linear combination of `{ x w | w ∈ S }`. -/
private theorem exists_linComb_of_ker_le {V : Type*} [Fintype V]
    (W : Submodule ℝ (V → ℝ)) (S : Set V) (v₀ : V)
    (hker : ∀ d ∈ W, (∀ w ∈ S, d w = 0) → d v₀ = 0) :
    ∃ a : V → ℝ, (∀ w, w ∉ S → a w = 0) ∧ ∀ x ∈ W, x v₀ = ∑ w, a w * x w := by
  classical
  let φ : W →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x w => if w ∈ S then x.1 w else 0
      map_add' := fun x y => by ext w; by_cases hw : w ∈ S <;> simp [hw]
      map_smul' := fun r x => by ext w; by_cases hw : w ∈ S <;> simp [hw] }
  let ψ : W →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.1 v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply hker x.1 x.2
    intro w hw
    have h0 := congrFun hx w
    simpa [φ, hw] using h0
  let φQ : (W ⧸ LinearMap.ker φ) →ₗ[ℝ] (V → ℝ) := (LinearMap.ker φ).liftQ φ le_rfl
  let ψQ : (W ⧸ LinearMap.ker φ) →ₗ[ℝ] ℝ := (LinearMap.ker φ).liftQ ψ hle
  have hker_bot : LinearMap.ker φQ = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective φQ hker_bot
  let L : (V → ℝ) →ₗ[ℝ] ℝ := ψQ.comp g
  let a : V → ℝ := fun w => if w ∈ S then L (Pi.single (M := fun _ : V => ℝ) w (1 : ℝ)) else 0
  refine ⟨a, fun w hw => by simp [a, hw], fun x hx => ?_⟩
  have hL : L (φ ⟨x, hx⟩) = x v₀ := by
    change ψQ (g (φQ (Submodule.Quotient.mk ⟨x, hx⟩))) = x v₀
    have hg_eq : g (φQ (Submodule.Quotient.mk ⟨x, hx⟩)) = Submodule.Quotient.mk ⟨x, hx⟩ :=
      LinearMap.congr_fun hg (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [hg_eq]
    rfl
  have hdecomp : φ ⟨x, hx⟩ =
      ∑ w : V, (φ ⟨x, hx⟩ w) • Pi.single (M := fun _ : V => ℝ) w (1 : ℝ) := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [← hL, hdecomp, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases hw : w ∈ S
  · simp [φ, a, hw, mul_comm]
  · simp [φ, a, hw]

/-- For a feasible `(E, W, B)`, there exists a single perturbation vector `d ∈ W` whose zero set
equals the exact set of derivable nodes `S := { v | ∃ s, EufLraDerives E B W v s }`. -/
private theorem exists_perturbation_dir {F V : Type*} {ar : F → ℕ}
    [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀) :
    ∃ d ∈ W, ∀ v : V, d v = 0 ↔ ∃ s : CompTerm F ar, EufLraDerives E B W v s := by
  let S : Set V := { v | ∃ s : CompTerm F ar, EufLraDerives E B W v s }
  have hex_single : ∀ v₀ : V, v₀ ∉ S → ∃ d ∈ W, (∀ w ∈ S, d w = 0) ∧ d v₀ ≠ 0 := by
    intro v₀ hv₀
    by_contra hnone
    push Not at hnone
    obtain ⟨a, ha_supp, hrow⟩ := exists_linComb_of_ker_le W S v₀ hnone
    have ha_self : a v₀ = 0 := ha_supp v₀ hv₀
    have hargs_ex : ∀ w : V, a w ≠ 0 →
        ∃ s : CompTerm F ar,
          EufLraDerives E B (W ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ)})
            w s := by
      intro w hw
      have hwS : w ∈ S := by
        by_contra hwNot; exact hw (ha_supp w hwNot)
      obtain ⟨sw, hsw⟩ := hwS
      exact ⟨sw, eufLraDerives_sup_span_single hfeas (fun t ht => hv₀ ⟨t, ht⟩) hsw⟩
    classical
    let s : V → CompTerm F ar := fun w =>
      if hw : a w ≠ 0 then (hargs_ex w hw).choose else CompTerm.const 0
    have hder : EufLraDerives E B W v₀ (CompTerm.linComb a s) := by
      refine EufLraDerives.gauss a s ha_self hrow fun w hw => ?_
      dsimp only [s]; split_ifs; exact (hargs_ex w hw).choose_spec
    exact hv₀ ⟨CompTerm.linComb a s, hder⟩
  have hind : ∀ T : Finset V,
      ∃ d ∈ W, (∀ w ∈ S, d w = 0) ∧ (∀ u ∈ T, u ∉ S → d u ≠ 0) := by
    intro T
    induction T using Finset.induction with
    | empty =>
        exact ⟨0, W.zero_mem, fun _ _ => rfl, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
    | @insert v T _ ih =>
        obtain ⟨d, hdW, hdS, hdT⟩ := ih
        by_cases hvS : v ∈ S
        · refine ⟨d, hdW, hdS, fun u hu huS => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | huT
          · exact absurd hvS huS
          · exact hdT u huT huS
        · by_cases hdv : d v ≠ 0
          · refine ⟨d, hdW, hdS, fun u hu huS => ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | huT
            · exact hdv
            · exact hdT u huT huS
          · push Not at hdv
            obtain ⟨d', hd'W, hd'S, hd'v⟩ := hex_single v hvS
            let bad : Finset ℝ := T.image (fun u => -(d u) / d' u)
            have hinf : (Set.Ioo (0 : ℝ) 1 \ (bad : Set ℝ)).Infinite :=
              (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff bad.finite_toSet
            obtain ⟨t, ht_ioo, ht_not⟩ := hinf.nonempty
            let dnew : V → ℝ := d + t • d'
            have hdnewW : dnew ∈ W := W.add_mem hdW (W.smul_mem t hd'W)
            have hdnewS : ∀ w ∈ S, dnew w = 0 := fun w hw => by
              simp [dnew, hdS w hw, hd'S w hw]
            refine ⟨dnew, hdnewW, hdnewS, fun u hu huS => ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | huT
            · simp only [dnew, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdv, zero_add]
              exact mul_ne_zero (ne_of_gt ht_ioo.1) hd'v
            · intro hzero
              have hdu : d u ≠ 0 := hdT u huT huS
              simp only [dnew, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
              have hd'u : d' u ≠ 0 := by
                intro h0; rw [h0, mul_zero, add_zero] at hzero; exact hdu hzero
              have ht_eq : t = -(d u) / d' u := by
                apply eq_div_of_mul_eq hd'u
                linarith
              exact ht_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, huT, ht_eq.symm⟩))
  obtain ⟨d, hdW, hdS, hdAll⟩ := hind Finset.univ
  refine ⟨d, hdW, fun v => ⟨fun h0 => ?_, fun hv => hdS v hv⟩⟩
  by_contra hvNot
  exact hdAll v (Finset.mem_univ v) hvNot h0

/-! ### Step 4: Non-Standard Hyperreal Completeness (Section 5.3, lines 951–968) -/

private theorem hyperreal_abs_epsilon_mul_lt (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |Hyperreal.epsilon * (s : ℝ*)| < (δ : ℝ*) := by
  have hden_pos : (0 : ℝ) < |s| + 1 := by positivity
  have heps : Hyperreal.epsilon < (((δ / (|s| + 1) : ℝ) : ℝ*)) :=
    Hyperreal.epsilon_lt_of_pos (div_pos hδ hden_pos)
  have hle : ((|s| : ℝ) : ℝ*) ≤ ((|s| + 1 : ℝ) : ℝ*) :=
    Hyperreal.coe_le_coe.mpr (by linarith)
  have hden_star_pos : (0 : ℝ*) < ((|s| + 1 : ℝ) : ℝ*) := Hyperreal.coe_pos.mpr hden_pos
  calc
    |Hyperreal.epsilon * (s : ℝ*)|
        = Hyperreal.epsilon * ((|s| : ℝ) : ℝ*) := by
          rw [abs_mul, abs_of_pos Hyperreal.epsilon_pos, Hyperreal.coe_abs]
    _ ≤ Hyperreal.epsilon * ((|s| + 1 : ℝ) : ℝ*) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt Hyperreal.epsilon_pos)
    _ < (((δ / (|s| + 1) : ℝ) : ℝ*)) * ((|s| + 1 : ℝ) : ℝ*) :=
          mul_lt_mul_of_pos_right heps hden_star_pos
    _ = (δ : ℝ*) := by
          rw [← Hyperreal.coe_mul, div_mul_cancel₀ δ (ne_of_gt hden_pos)]

private theorem hyperreal_lin_indep {r₁ s₁ r₂ s₂ : ℝ}
    (h : (r₁ : ℝ*) + Hyperreal.epsilon * (s₁ : ℝ*) = (r₂ : ℝ*) + Hyperreal.epsilon * (s₂ : ℝ*)) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hr : r₁ = r₂ := by
    by_contra hne
    have hpos : (0 : ℝ) < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hsub : ((r₁ - r₂ : ℝ) : ℝ*) = Hyperreal.epsilon * ((s₂ - s₁ : ℝ) : ℝ*) := by
      rw [Hyperreal.coe_sub, Hyperreal.coe_sub]
      linear_combination h
    have habs : ((|r₁ - r₂| : ℝ) : ℝ*) = |Hyperreal.epsilon * ((s₂ - s₁ : ℝ) : ℝ*)| := by
      rw [Hyperreal.coe_abs, hsub]
    have hlt := hyperreal_abs_epsilon_mul_lt (s₂ - s₁) hpos
    rw [← habs] at hlt
    exact lt_irrefl _ hlt
  subst hr
  have hs_eq : Hyperreal.epsilon * (s₁ : ℝ*) = Hyperreal.epsilon * (s₂ : ℝ*) := by
    linear_combination h
  have hs_star : (s₁ : ℝ*) = (s₂ : ℝ*) := mul_left_cancel₀ Hyperreal.epsilon_ne_zero hs_eq
  exact ⟨rfl, Hyperreal.coe_eq_coe.mp hs_star⟩

/-- **Completeness of `EufLraDerives` over `Hyperreal` (`ℝ*`, Section 5.3, lines 951–968)**:
given a Nelson–Oppen consistent, feasible EUF + LRA state `(E, W, B)` with shared equalities, if
node `y` has no derivation in `EufLraDerives E B W`, then there exists a single hyperreal model
`M : EUFLRAModel E W B Hyperreal.coeRingHom` in which `M.val y` is strictly non-standard while
every computable term evaluates to a standard real — hence `M.val y ≠ s.eval _ M.interp` for ALL
`s : CompTerm F ar` simultaneously. -/
theorem proposition_4_hyperreal_completeness {F V : Type*} {ar : F → ℕ}
    [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀)
    (hshare_to_W : ∀ u v : V, E.eqRel u v → ∀ x ∈ W, x u = x v)
    (hshare_to_E : ∀ u v : V, (∀ x ∈ W, B.Satisfies x → x u = x v) → E.eqRel u v)
    (y : V) (hnot : ∀ s : CompTerm F ar, ¬ EufLraDerives E B W y s) :
    ∃ M : EUFLRAModel E W B Hyperreal.coeRingHom,
      ∀ s : CompTerm F ar, M.val y ≠ s.eval Hyperreal.coeRingHom.toRingHom M.interp := by
  classical
  obtain ⟨x, hxW, hxB, hxint, hxsep⟩ := exists_relative_interior_generic W B hfeas
  obtain ⟨d, hdW, hd_iff⟩ := exists_perturbation_dir E W B hfeas
  let val : V → ℝ* := fun v => (x v : ℝ*) + Hyperreal.epsilon * (d v : ℝ*)
  have hval_eq_rel : ∀ u v : V, val u = val v → E.eqRel u v := by
    intro u v huv
    obtain ⟨hxu, _⟩ := hyperreal_lin_indep huv
    exact hshare_to_E u v (hxsep u v hxu)
  have hrel_val_eq : ∀ u v : V, E.eqRel u v → val u = val v := by
    intro u v huv
    simp only [val, hshare_to_W u v huv x hxW, hshare_to_W u v huv d hdW]
  let interp : ∀ f : F, (Fin (ar f) → ℝ*) → ℝ* := fun f args =>
    if h : ∃ (t : V) (a : Fin (ar f) → V), ⟨f, t, a⟩ ∈ E.apps ∧ ∀ i, val (a i) = args i
    then val h.choose
    else 0
  have hsatApp : ∀ (f : F) (t : V) (a : Fin (ar f) → V),
      ⟨f, t, a⟩ ∈ E.apps → val t = interp f (fun i => val (a i)) := by
    intro f t a happ
    have hex : ∃ (t' : V) (a' : Fin (ar f) → V),
        ⟨f, t', a'⟩ ∈ E.apps ∧ ∀ i, val (a' i) = val (a i) :=
      ⟨t, a, happ, fun _ => rfl⟩
    dsimp only [interp]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨a', happ', hargs'⟩ := hex.choose_spec
    exact hrel_val_eq t hex.choose (E.cong f t hex.choose a a' happ happ'
      (fun i => hval_eq_rel (a i) (a' i) (hargs' i).symm))
  have hsatLin : ∀ c : V → ℝ, (∀ z ∈ W, ∑ v, c v * z v = 0) →
      ∑ v, Hyperreal.coeRingHom (c v) * val v = 0 := by
    intro c hc
    have hcx : ∑ v, c v * x v = 0 := hc x hxW
    have hcd : ∑ v, c v * d v = 0 := hc d hdW
    calc
      ∑ v, Hyperreal.coeRingHom (c v) * val v
          = (∑ v, ((c v * x v : ℝ) : ℝ*)) +
              Hyperreal.epsilon * (∑ v, ((c v * d v : ℝ) : ℝ*)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            change (c v : ℝ*) * ((x v : ℝ*) + Hyperreal.epsilon * (d v : ℝ*)) =
              ((c v * x v : ℝ) : ℝ*) + Hyperreal.epsilon * ((c v * d v : ℝ) : ℝ*)
            rw [Hyperreal.coe_mul, Hyperreal.coe_mul]
            ring
      _ = ((∑ v, c v * x v : ℝ) : ℝ*) +
            Hyperreal.epsilon * ((∑ v, c v * d v : ℝ) : ℝ*) := by
            have h1 : ∑ v, ((c v * x v : ℝ) : ℝ*) = ((∑ v, c v * x v : ℝ) : ℝ*) :=
              (map_sum Hyperreal.coeRingHom (fun v => c v * x v) Finset.univ).symm
            have h2 : ∑ v, ((c v * d v : ℝ) : ℝ*) = ((∑ v, c v * d v : ℝ) : ℝ*) :=
              (map_sum Hyperreal.coeRingHom (fun v => c v * d v) Finset.univ).symm
            rw [h1, h2]
      _ = 0 := by rw [hcx, hcd, Hyperreal.coe_zero, mul_zero, add_zero]
  have hsatLo : ∀ (v : V) (r : ℝ), B.lo v = (r : WithBot ℝ) → Hyperreal.coeRingHom r ≤ val v := by
    intro v r hlo
    change (r : ℝ*) ≤ (x v : ℝ*) + Hyperreal.epsilon * (d v : ℝ*)
    by_cases hfix : ∃ c : ℝ, IsFixed W B v c
    · obtain ⟨c, hc⟩ := hfix
      have hdv : d v = 0 := (hd_iff v).mpr ⟨CompTerm.const c, EufLraDerives.fixed hc⟩
      rw [VarBounds.satisfies_iff] at hxB
      have hxr : r ≤ x v := by
        have := (hxB v).1; rwa [hlo, WithBot.coe_le_coe] at this
      simp only [hdv, Hyperreal.coe_zero, mul_zero, add_zero, Hyperreal.coe_le_coe]
      exact hxr
    · have hlt : r < x v := by
        have := (hxint v hfix).1; rwa [hlo, WithBot.coe_lt_coe] at this
      have habs := hyperreal_abs_epsilon_mul_lt (d v) (sub_pos.mpr hlt)
      have hlow := (abs_lt.mp habs).1
      rw [Hyperreal.coe_sub] at hlow
      linarith
  have hsatHi : ∀ (v : V) (r : ℝ), B.hi v = (r : WithTop ℝ) → val v ≤ Hyperreal.coeRingHom r := by
    intro v r hhi
    change (x v : ℝ*) + Hyperreal.epsilon * (d v : ℝ*) ≤ (r : ℝ*)
    by_cases hfix : ∃ c : ℝ, IsFixed W B v c
    · obtain ⟨c, hc⟩ := hfix
      have hdv : d v = 0 := (hd_iff v).mpr ⟨CompTerm.const c, EufLraDerives.fixed hc⟩
      rw [VarBounds.satisfies_iff] at hxB
      have hxr : x v ≤ r := by
        have := (hxB v).2; rwa [hhi, WithTop.coe_le_coe] at this
      simp only [hdv, Hyperreal.coe_zero, mul_zero, add_zero, Hyperreal.coe_le_coe]
      exact hxr
    · have hlt : x v < r := by
        have := (hxint v hfix).2; rwa [hhi, WithTop.coe_lt_coe] at this
      have habs := hyperreal_abs_epsilon_mul_lt (d v) (sub_pos.mpr hlt)
      have hhigh := (abs_lt.mp habs).2
      rw [Hyperreal.coe_sub] at hhigh
      linarith
  let M : EUFLRAModel E W B Hyperreal.coeRingHom :=
    { val := val
      interp := interp
      satEq := hrel_val_eq
      satApp := hsatApp
      satLin := hsatLin
      satLo := hsatLo
      satHi := hsatHi }
  have hstd : ∀ s : CompTerm F ar, ∃ r : ℝ,
      s.eval Hyperreal.coeRingHom.toRingHom interp = (r : ℝ*) := by
    intro s
    induction s with
    | const c => exact ⟨c, CompTerm.eval_const _ _ c⟩
    | add s₁ s₂ ih₁ ih₂ =>
        obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂
        exact ⟨r₁ + r₂, by rw [CompTerm.eval_add, hr₁, hr₂, Hyperreal.coe_add]⟩
    | smul a s₁ ih =>
        obtain ⟨r₁, hr₁⟩ := ih
        refine ⟨a * r₁, ?_⟩
        rw [CompTerm.eval_smul, hr₁]
        exact (Hyperreal.coe_mul a r₁).symm
    | app f args ih =>
        rw [CompTerm.eval_app]
        change ∃ r : ℝ, (if h : ∃ (t : V) (a : Fin (ar f) → V), ⟨f, t, a⟩ ∈ E.apps ∧
            ∀ i, val (a i) = (args i).eval Hyperreal.coeRingHom.toRingHom interp
          then val h.choose else 0) = (r : ℝ*)
        split_ifs with hex
        · obtain ⟨a, happ, hargs⟩ := hex.choose_spec
          have ha_der : ∀ i : Fin (ar f),
              ∃ si : CompTerm F ar, EufLraDerives E B W (a i) si := by
            intro i
            obtain ⟨ri, hri⟩ := ih i
            have heq : (x (a i) : ℝ*) + Hyperreal.epsilon * (d (a i) : ℝ*) =
                (ri : ℝ*) + Hyperreal.epsilon * ((0 : ℝ) : ℝ*) := by
              rw [Hyperreal.coe_zero, mul_zero, add_zero, ← hri]
              exact hargs i
            have hd0 : d (a i) = 0 := (hyperreal_lin_indep heq).2
            exact (hd_iff (a i)).mp hd0
          choose si hsi using ha_der
          have ht_der : EufLraDerives E B W hex.choose (CompTerm.app f si) :=
            EufLraDerives.cong f a si (E.eqRel.refl _) happ hsi
          have hdt0 : d hex.choose = 0 := (hd_iff hex.choose).mpr ⟨_, ht_der⟩
          refine ⟨x hex.choose, ?_⟩
          change (x hex.choose : ℝ*) + Hyperreal.epsilon * (d hex.choose : ℝ*) = (x hex.choose : ℝ*)
          rw [hdt0, Hyperreal.coe_zero, mul_zero, add_zero]
        · exact ⟨0, Hyperreal.coe_zero.symm⟩
  refine ⟨M, fun s hs => ?_⟩
  obtain ⟨r, hr⟩ := hstd s
  have hEq : (x y : ℝ*) + Hyperreal.epsilon * (d y : ℝ*) =
      (r : ℝ*) + Hyperreal.epsilon * ((0 : ℝ) : ℝ*) := by
    rw [Hyperreal.coe_zero, mul_zero, add_zero, ← hr]
    exact hs
  have hdy : d y = 0 := (hyperreal_lin_indep hEq).2
  obtain ⟨s₀, hs₀⟩ := (hd_iff y).mp hdy
  exact hnot s₀ hs₀

/-! ### Step 5: Standard Real Completeness (Section 5.3) -/

/-- Finite set of values of all subterms of `s : CompTerm F ar` under `(RingHom.id ℝ, interp)`. -/
private noncomputable def compTermSubVals {F : Type*} {ar : F → ℕ}
    (interp : ∀ f : F, (Fin (ar f) → ℝ) → ℝ) : CompTerm F ar → Finset ℝ
  | .const c => {c}
  | .add s₁ s₂ =>
      insert ((CompTerm.add s₁ s₂).eval (RingHom.id ℝ) interp)
        (compTermSubVals interp s₁ ∪ compTermSubVals interp s₂)
  | .smul a s₁ =>
      insert ((CompTerm.smul a s₁).eval (RingHom.id ℝ) interp)
        (compTermSubVals interp s₁)
  | .app f args =>
      insert ((CompTerm.app f args).eval (RingHom.id ℝ) interp)
        (Finset.univ.biUnion fun i => compTermSubVals interp (args i))

private theorem eval_mem_compTermSubVals {F : Type*} {ar : F → ℕ}
    (interp : ∀ f : F, (Fin (ar f) → ℝ) → ℝ) (s : CompTerm F ar) :
    s.eval (RingHom.id ℝ) interp ∈ compTermSubVals interp s := by
  cases s with
  | const c => simp [compTermSubVals]
  | add s₁ s₂ => exact Finset.mem_insert_self _ _
  | smul a s₁ => exact Finset.mem_insert_self _ _
  | app f args => exact Finset.mem_insert_self _ _

/-- **Completeness of `EufLraDerives` over standard `ℝ`**:
under the same Nelson–Oppen consistency and equality-sharing hypotheses, if node `y` has no
derivation in `EufLraDerives E B W`, then for every computable term `s : CompTerm F ar` there
exists a real model `M : EUFLRAModel E W B (OrderRingHom.id ℝ)` with
`M.val y ≠ s.eval (RingHom.id ℝ) M.interp`. -/
theorem proposition_4_real_completeness {F V : Type*} {ar : F → ℕ}
    [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀)
    (hshare_to_W : ∀ u v : V, E.eqRel u v → ∀ x ∈ W, x u = x v)
    (hshare_to_E : ∀ u v : V, (∀ x ∈ W, B.Satisfies x → x u = x v) → E.eqRel u v)
    (y : V) (hnot : ∀ s : CompTerm F ar, ¬ EufLraDerives E B W y s)
    (s : CompTerm F ar) :
    ∃ M : EUFLRAModel E W B (OrderRingHom.id ℝ),
      M.val y ≠ s.eval (RingHom.id ℝ) M.interp := by
  classical
  obtain ⟨x, hxW, hxB, hxint, hxsep⟩ := exists_relative_interior_generic W B hfeas
  obtain ⟨d, hdW, hd_iff⟩ := exists_perturbation_dir E W B hfeas
  let S : Set V := { v | ∃ t : CompTerm F ar, EufLraDerives E B W v t }
  -- Reference real interpretation agreeing with `E.apps` on `S`-tuples and `0` elsewhere.
  let interp₀ : ∀ f : F, (Fin (ar f) → ℝ) → ℝ := fun f args =>
    if h : ∃ (t : V) (a : Fin (ar f) → V),
        ⟨f, t, a⟩ ∈ E.apps ∧ (∀ i, a i ∈ S) ∧ (∀ i, x (a i) = args i)
    then x h.choose
    else 0
  let subVals : Finset ℝ := compTermSubVals interp₀ s
  -- Compute a strictly positive `εmax` keeping `x + δ • d` inside all non-fixed bounds.
  let dlo : V → ℝ := fun v => match B.lo v with | ⊥ => 1 | (a : ℝ) => x v - a
  let dhi : V → ℝ := fun v => match B.hi v with | ⊤ => 1 | (b : ℝ) => b - x v
  let margin : V → ℝ := fun v =>
    if ∃ c : ℝ, IsFixed W B v c then 1 else min (dlo v) (dhi v) / (|d v| + 1)
  have hdlo_pos : ∀ v : V, (¬ ∃ c : ℝ, IsFixed W B v c) → 0 < dlo v := by
    intro v hfix
    have hxlo := (hxint v hfix).1
    dsimp only [dlo]
    cases hlo : B.lo v with
    | bot => norm_num
    | coe a => rw [hlo, WithBot.coe_lt_coe] at hxlo; linarith
  have hdhi_pos : ∀ v : V, (¬ ∃ c : ℝ, IsFixed W B v c) → 0 < dhi v := by
    intro v hfix
    have hxhi := (hxint v hfix).2
    dsimp only [dhi]
    cases hhi : B.hi v with
    | top => norm_num
    | coe b => rw [hhi, WithTop.coe_lt_coe] at hxhi; linarith
  have hmargin_pos : ∀ v : V, 0 < margin v := by
    intro v
    dsimp only [margin]
    split_ifs with hfix
    · norm_num
    · exact div_pos (lt_min (hdlo_pos v hfix) (hdhi_pos v hfix)) (by positivity)
  let εmax : ℝ := Finset.univ.fold min 1 margin
  have hεmax_pos : 0 < εmax := by
    have hlt : ∀ T : Finset V, 0 < T.fold min 1 margin := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert v T hvn ih =>
          rw [Finset.fold_insert hvn]
          exact lt_min (hmargin_pos v) ih
    exact hlt Finset.univ
  have hεmax_le : ∀ v : V, εmax ≤ margin v := by
    intro v
    have hle : ∀ (T : Finset V), v ∈ T → T.fold min 1 margin ≤ margin v := by
      intro T hvT
      induction T using Finset.induction with
      | empty => exact absurd hvT (Finset.notMem_empty _)
      | insert u T hun ih =>
          rw [Finset.fold_insert hun]
          rcases Finset.mem_insert.mp hvT with rfl | hvT'
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih hvT')
    exact hle Finset.univ (Finset.mem_univ v)
  -- Finite bad set of perturbations causing pair collisions or subterm collisions.
  let badPairs : Finset ℝ :=
    (Finset.univ : Finset (V × V)).image (fun p => (x p.2 - x p.1) / (d p.1 - d p.2))
  let badVals : Finset ℝ :=
    ((Finset.univ : Finset V) ×ˢ subVals).image (fun p => (p.2 - x p.1) / d p.1)
  have hinf : (Set.Ioo (0 : ℝ) εmax \ ((badPairs ∪ badVals : Finset ℝ) : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hεmax_pos).sdiff (badPairs ∪ badVals).finite_toSet
  obtain ⟨δ, hδ_ioo, hδ_not⟩ := hinf.nonempty
  have hδ_not_pairs : δ ∉ badPairs := fun h =>
    hδ_not (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
  have hδ_not_vals : δ ∉ badVals := fun h =>
    hδ_not (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
  let xδ : V → ℝ := x + δ • d
  have hxδW : xδ ∈ W := W.add_mem hxW (W.smul_mem δ hdW)
  have hxδ_eq_rel : ∀ u v : V, xδ u = xδ v → E.eqRel u v := by
    intro u v huv
    by_contra hnot_rel
    have hxu_ne : x u ≠ x v := fun h => hnot_rel (hshare_to_E u v (hxsep u v h))
    simp only [xδ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at huv
    have hlin : δ * (d u - d v) = x v - x u := by linarith
    have hden : d u - d v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hlin; exact hxu_ne (sub_eq_zero.mp hlin.symm).symm
    have hδ_eq : δ = (x v - x u) / (d u - d v) := eq_div_of_mul_eq hden hlin
    exact hδ_not_pairs (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, hδ_eq.symm⟩)
  have hxδ_avoid : ∀ v : V, v ∉ S → ∀ r ∈ subVals, xδ v ≠ r := by
    intro v hv r hr heq
    have hdv : d v ≠ 0 := fun h0 => hv ((hd_iff v).mp h0)
    simp only [xδ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
    have hδ_eq : δ = (r - x v) / d v := eq_div_of_mul_eq hdv (by linarith)
    exact hδ_not_vals (Finset.mem_image.mpr
      ⟨(v, r), Finset.mem_product.mpr ⟨Finset.mem_univ v, hr⟩, hδ_eq.symm⟩)
  let interpδ : ∀ f : F, (Fin (ar f) → ℝ) → ℝ := fun f args =>
    if h : ∃ (t : V) (a : Fin (ar f) → V), ⟨f, t, a⟩ ∈ E.apps ∧ ∀ i, xδ (a i) = args i
    then xδ h.choose
    else 0
  have hsatEq : ∀ u v : V, E.eqRel u v → xδ u = xδ v :=
    fun u v huv => hshare_to_W u v huv xδ hxδW
  have hsatApp : ∀ (f : F) (t : V) (a : Fin (ar f) → V),
      ⟨f, t, a⟩ ∈ E.apps → xδ t = interpδ f (fun i => xδ (a i)) := by
    intro f t a happ
    have hex : ∃ (t' : V) (a' : Fin (ar f) → V),
        ⟨f, t', a'⟩ ∈ E.apps ∧ ∀ i, xδ (a' i) = xδ (a i) :=
      ⟨t, a, happ, fun _ => rfl⟩
    dsimp only [interpδ]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨a', happ', hargs'⟩ := hex.choose_spec
    exact hsatEq t hex.choose (E.cong f t hex.choose a a' happ happ'
      (fun i => hxδ_eq_rel (a i) (a' i) (hargs' i).symm))
  have hmul_bound : ∀ v : V, (¬ ∃ c : ℝ, IsFixed W B v c) →
      |δ * d v| ≤ min (dlo v) (dhi v) := by
    intro v hfix
    have hδ_le : δ ≤ margin v := le_trans (le_of_lt hδ_ioo.2) (hεmax_le v)
    simp only [margin, hfix, ↓reduceIte] at hδ_le
    have hden : 0 < |d v| + 1 := by positivity
    have hmin_pos : 0 ≤ min (dlo v) (dhi v) :=
      le_of_lt (lt_min (hdlo_pos v hfix) (hdhi_pos v hfix))
    rw [abs_mul, abs_of_pos hδ_ioo.1]
    calc
      δ * |d v| ≤ (min (dlo v) (dhi v) / (|d v| + 1)) * |d v| :=
        mul_le_mul_of_nonneg_right hδ_le (abs_nonneg _)
      _ ≤ (min (dlo v) (dhi v) / (|d v| + 1)) * (|d v| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hmin_pos (le_of_lt hden))
      _ = min (dlo v) (dhi v) := div_mul_cancel₀ _ (ne_of_gt hden)
  have hsatLo : ∀ (v : V) (r : ℝ), B.lo v = (r : WithBot ℝ) → OrderRingHom.id ℝ r ≤ xδ v := by
    intro v r hlo
    change r ≤ x v + δ * d v
    by_cases hfix : ∃ c : ℝ, IsFixed W B v c
    · obtain ⟨c, hc⟩ := hfix
      have hdv : d v = 0 := (hd_iff v).mpr ⟨CompTerm.const c, EufLraDerives.fixed hc⟩
      rw [VarBounds.satisfies_iff] at hxB
      have hxr : r ≤ x v := by have := (hxB v).1; rwa [hlo, WithBot.coe_le_coe] at this
      simp [hdv, hxr]
    · have habs : |δ * d v| ≤ x v - r :=
        le_trans (hmul_bound v hfix) (by simp [dlo, hlo])
      linarith [(abs_le.mp habs).1]
  have hsatHi : ∀ (v : V) (r : ℝ), B.hi v = (r : WithTop ℝ) → xδ v ≤ OrderRingHom.id ℝ r := by
    intro v r hhi
    change x v + δ * d v ≤ r
    by_cases hfix : ∃ c : ℝ, IsFixed W B v c
    · obtain ⟨c, hc⟩ := hfix
      have hdv : d v = 0 := (hd_iff v).mpr ⟨CompTerm.const c, EufLraDerives.fixed hc⟩
      rw [VarBounds.satisfies_iff] at hxB
      have hxr : x v ≤ r := by have := (hxB v).2; rwa [hhi, WithTop.coe_le_coe] at this
      simp [hdv, hxr]
    · have habs : |δ * d v| ≤ r - x v :=
        le_trans (hmul_bound v hfix) (by simp [dhi, hhi])
      linarith [(abs_le.mp habs).2]
  -- Show `interpδ` agrees with `interp₀` on every subterm of `s`.
  have heval_eq : ∀ u : CompTerm F ar, compTermSubVals interp₀ u ⊆ subVals →
      u.eval (RingHom.id ℝ) interpδ = u.eval (RingHom.id ℝ) interp₀ := by
    intro u
    induction u with
    | const c => intro _; rw [CompTerm.eval_const, CompTerm.eval_const]
    | add u₁ u₂ ih₁ ih₂ =>
        intro hsub
        have h1 : compTermSubVals interp₀ u₁ ⊆ subVals := fun r hr =>
          hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hr))
        have h2 : compTermSubVals interp₀ u₂ ⊆ subVals := fun r hr =>
          hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hr))
        rw [CompTerm.eval_add, CompTerm.eval_add, ih₁ h1, ih₂ h2]
    | smul a u₁ ih =>
        intro hsub
        have h1 : compTermSubVals interp₀ u₁ ⊆ subVals := fun r hr =>
          hsub (Finset.mem_insert_of_mem hr)
        rw [CompTerm.eval_smul, CompTerm.eval_smul, ih h1]
    | app f args ih =>
        intro hsub
        have harg_sub : ∀ i : Fin (ar f), compTermSubVals interp₀ (args i) ⊆ subVals :=
          fun i r hr => hsub (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hr⟩))
        have harg_eq : (fun i => (args i).eval (RingHom.id ℝ) interpδ) =
            (fun i => (args i).eval (RingHom.id ℝ) interp₀) :=
          funext fun i => ih i (harg_sub i)
        rw [CompTerm.eval_app, CompTerm.eval_app, harg_eq]
        dsimp only [interpδ, interp₀]
        split_ifs with hδ_ex h0_ex h0_ex
        · obtain ⟨a, happ, hargs⟩ := hδ_ex.choose_spec
          have haS : ∀ i, a i ∈ S := by
            intro i
            by_contra haNot
            exact hxδ_avoid (a i) haNot _
              (harg_sub i (eval_mem_compTermSubVals interp₀ (args i))) (hargs i)
          have hax : ∀ i, x (a i) = (args i).eval (RingHom.id ℝ) interp₀ := fun i => by
            have h0 : d (a i) = 0 := (hd_iff (a i)).mpr (haS i)
            simpa [xδ, h0] using hargs i
          obtain ⟨a', happ', _, hax'⟩ := h0_ex.choose_spec
          choose si hsi using haS
          have htS : hδ_ex.choose ∈ S :=
            ⟨CompTerm.app f si, EufLraDerives.cong f a si (E.eqRel.refl _) happ hsi⟩
          have hdt0 : d hδ_ex.choose = 0 := (hd_iff hδ_ex.choose).mpr htS
          have ht_eq_x : xδ hδ_ex.choose = x hδ_ex.choose := by simp [xδ, hdt0]
          rw [ht_eq_x]
          exact hshare_to_W hδ_ex.choose h0_ex.choose
            (E.cong f hδ_ex.choose h0_ex.choose a a' happ happ' (fun i =>
              hshare_to_E (a i) (a' i) (hxsep (a i) (a' i) ((hax i).trans (hax' i).symm)))) x hxW
        · exfalso
          obtain ⟨a, happ, hargs⟩ := hδ_ex.choose_spec
          have haS : ∀ i, a i ∈ S := by
            intro i
            by_contra haNot
            exact hxδ_avoid (a i) haNot _
              (harg_sub i (eval_mem_compTermSubVals interp₀ (args i))) (hargs i)
          have hax : ∀ i, x (a i) = (args i).eval (RingHom.id ℝ) interp₀ := fun i => by
            have h0 : d (a i) = 0 := (hd_iff (a i)).mpr (haS i)
            simpa [xδ, h0] using hargs i
          exact h0_ex ⟨hδ_ex.choose, a, happ, haS, hax⟩
        · exfalso
          obtain ⟨t', a', happ', ha'S, hax'⟩ := h0_ex
          refine hδ_ex ⟨t', a', happ', fun i => ?_⟩
          have h0 : d (a' i) = 0 := (hd_iff (a' i)).mpr (ha'S i)
          simpa [xδ, h0] using hax' i
        · rfl
  let M : EUFLRAModel E W B (OrderRingHom.id ℝ) :=
    { val := xδ
      interp := interpδ
      satEq := hsatEq
      satApp := hsatApp
      satLin := fun c hc => by simpa using hc xδ hxδW
      satLo := hsatLo
      satHi := hsatHi }
  refine ⟨M, ?_⟩
  change xδ y ≠ s.eval (RingHom.id ℝ) interpδ
  rw [heval_eq s (Finset.Subset.refl _)]
  exact hxδ_avoid y (fun ⟨t, ht⟩ => hnot t ht) _ (eval_mem_compTermSubVals interp₀ s)

/-! ### Full Proposition 4 (`prop:unique-euf-lra`) and Non-Vacuity Witness -/

/-- **Proposition 4 (`prop:unique-euf-lra`, lines 938–968)**:
for any Nelson–Oppen consistent, feasible EUF + LRA state `(E, W, B)` with shared equalities,
the unique-solution calculus `EufLraDerives` terminates in finitely many bounded steps and is both
sound and complete for determining whether a variable `y : V` is uniquely determined by a
computable term `s : CompTerm F ar` — equivalently over all standard real models `ℝ` and over all
hyperreal models `ℝ*`. -/
theorem proposition_4_euf_lra_unique {F V : Type*} {ar : F → ℕ}
    [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    (hfeas : ∃ x₀ ∈ W, B.Satisfies x₀)
    (hshare_to_W : ∀ u v : V, E.eqRel u v → ∀ x ∈ W, x u = x v)
    (hshare_to_E : ∀ u v : V, (∀ x ∈ W, B.Satisfies x → x u = x v) → E.eqRel u v)
    (y : V) :
    ((∃ s : CompTerm F ar, EufLraDerives E B W y s) ↔
      ∃ s : CompTerm F ar,
        EufLraDerivesBounded E B (Fintype.card V - Module.finrank ℝ W) (Fintype.card V) W y s) ∧
    ((∃ s : CompTerm F ar, EufLraDerives E B W y s) ↔
      ∃ s : CompTerm F ar, ∀ M : EUFLRAModel E W B (OrderRingHom.id ℝ),
        M.val y = s.eval (RingHom.id ℝ) M.interp) ∧
    ((∃ s : CompTerm F ar, EufLraDerives E B W y s) ↔
      ∃ s : CompTerm F ar, ∀ M : EUFLRAModel E W B Hyperreal.coeRingHom,
        M.val y = s.eval Hyperreal.coeRingHom.toRingHom M.interp) := by
  refine ⟨eufLraDerives_finite_saturation E W B y,
    ⟨fun ⟨s, hs⟩ => ⟨s, fun M => eufLraDerives_sound_real hs M⟩, fun ⟨s, hs⟩ => ?_⟩,
    ⟨fun ⟨s, hs⟩ => ⟨s, fun M => eufLraDerives_sound_hyperreal hs M⟩, fun ⟨s, hs⟩ => ?_⟩⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨M, hne⟩ :=
      proposition_4_real_completeness E W B hfeas hshare_to_W hshare_to_E y hnot s
    exact hne (hs M)
  · by_contra hnot
    push Not at hnot
    obtain ⟨M, hne⟩ :=
      proposition_4_hyperreal_completeness E W B hfeas hshare_to_W hshare_to_E y hnot
    exact hne s (hs M)

/-- **Unconditional non-degenerate joint non-vacuity witness for Proposition 4**:
on computable signature `{a/0, g/1}` (`Fin 2`, arities `![0, 1]`), nodes `V = Fin 4`
(`0 := a`, `1 := g(a)`, `2 := y`, `3 := u`), linear constraint `W = { x | x 2 = 2 * x 1 + x 0 }`,
and non-degenerate interval bounds `0 ≤ x 0 ≤ 2`, `0 ≤ x 3 ≤ 5`:
1. All Nelson–Oppen feasibility and equality-sharing hypotheses of `proposition_4_euf_lra_unique`
   hold simultaneously.
2. Node `2` (`y`) is derivable in `EufLraDerives` (exercising `rep`, `cong`, and `gauss` together),
   hence uniquely determined by `2·g(a) + a` in every real and hyperreal model.
3. Node `3` (`u`) is NOT derivable in `EufLraDerives`, hence admits a hyperreal model disagreeing
   with every computable term simultaneously (and for each term, a standard real model). -/
theorem proposition_4_non_vacuity_witness :
    let ar : Fin 2 → ℕ := fun | 0 => 0 | 1 => 1
    let aT : CompTerm (Fin 2) ar := CompTerm.app 0 Fin.elim0
    let E : EUFGraph (Fin 2) ar (Fin 4) :=
      { eqRel := Setoid.ker id
        apps := {⟨0, 0, Fin.elim0⟩, ⟨1, 1, fun _ => 0⟩}
        cong := by
          rintro f t₁ t₂ a₁ a₂ (h1 | h1) (h2 | h2) _ <;>
            cases h1 <;> cases h2 <;> rfl
        rep := fun | 0 => some aT | 1 => none | 2 => none | 3 => none
        rep_sound := by
          intro K _ embed interp val _ happ v s hrep
          fin_cases v
          · cases hrep
            exact (happ 0 0 Fin.elim0 (Or.inl rfl)).trans
              ((congrArg (interp 0) (funext fun i => Fin.elim0 i)).trans
                (CompTerm.eval_app embed interp 0 Fin.elim0).symm)
          · cases hrep
          · cases hrep
          · cases hrep }
    let W : Submodule ℝ (Fin 4 → ℝ) :=
      { carrier := {x | x 2 = 2 * x 1 + x 0}
        add_mem' := fun hx hy => by
          simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢; linarith
        zero_mem' := by simp
        smul_mem' := fun r x hx => by
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]; ring }
    let B : VarBounds (Fin 4) :=
      { lo := fun | 0 => ((0 : ℝ) : WithBot ℝ) | 1 => ⊥ | 2 => ⊥ | 3 => ((0 : ℝ) : WithBot ℝ)
        hi := fun | 0 => ((2 : ℝ) : WithTop ℝ) | 1 => ⊤ | 2 => ⊤ | 3 => ((5 : ℝ) : WithTop ℝ) }
    (∃ x₀ ∈ W, B.Satisfies x₀) ∧
    (∀ u v : Fin 4, E.eqRel u v → ∀ x ∈ W, x u = x v) ∧
    (∀ u v : Fin 4, (∀ x ∈ W, B.Satisfies x → x u = x v) → E.eqRel u v) ∧
    (∃ s : CompTerm (Fin 2) ar, EufLraDerives E B W 2 s) ∧
    (∀ s : CompTerm (Fin 2) ar, ¬ EufLraDerives E B W 3 s) := by
  intro ar aT E W B
  let p₀ : Fin 4 → ℝ := fun | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 3
  have hp₀W : p₀ ∈ W := by change (5 : ℝ) = 2 * 2 + 1; norm_num
  have hp₀B : B.Satisfies p₀ := by
    rw [VarBounds.satisfies_iff]
    intro v
    fin_cases v
    · exact ⟨WithBot.coe_le_coe.mpr (by norm_num), WithTop.coe_le_coe.mpr (by norm_num)⟩
    · exact ⟨bot_le, le_top⟩
    · exact ⟨bot_le, le_top⟩
    · exact ⟨WithBot.coe_le_coe.mpr (by norm_num), WithTop.coe_le_coe.mpr (by norm_num)⟩
  have hshareW : ∀ u v : Fin 4, E.eqRel u v → ∀ x ∈ W, x u = x v := by
    intro u v huv x _
    have hEq : u = v := huv
    subst hEq; rfl
  have hshareE : ∀ u v : Fin 4, (∀ x ∈ W, B.Satisfies x → x u = x v) → E.eqRel u v := by
    intro u v h
    have h0 := h p₀ hp₀W hp₀B
    change u = v
    fin_cases u <;> fin_cases v <;> simp [p₀] at h0 <;> rfl
  refine ⟨⟨p₀, hp₀W, hp₀B⟩, hshareW, hshareE, ?_, ?_⟩
  · -- Derive `2 ↝ 2·g(a) + a` via `rep` → `cong` → `gauss`.
    let coeff : Fin 4 → ℝ := fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0
    let gT : CompTerm (Fin 2) ar := CompTerm.app 1 (fun _ => aT)
    let ts : Fin 4 → CompTerm (Fin 2) ar := fun | 0 => aT | 1 => gT | 2 => aT | 3 => aT
    refine ⟨CompTerm.linComb coeff ts, EufLraDerives.gauss coeff ts rfl ?_ ?_⟩
    · intro x hx
      have hxW : x 2 = 2 * x 1 + x 0 := hx
      simp only [Fin.sum_univ_four, coeff]
      linarith
    · intro w hw
      fin_cases w
      · exact EufLraDerives.rep rfl
      · exact EufLraDerives.cong 1 (fun _ => 0) (fun _ => aT) rfl (Or.inr rfl)
          (fun _ => EufLraDerives.rep rfl)
      · exact absurd rfl hw
      · exact absurd rfl hw
  · -- Show node `3` (`u`) is NOT derivable using soundness on two models differing only at `3`.
    intro s hs
    let M₁ : EUFLRAModel E W B (OrderRingHom.id ℝ) :=
      { val := ![1, 2, 5, 1]
        interp := fun f _ => match f with | 0 => 1 | 1 => 2
        satEq := fun u v huv => by have hEq : u = v := huv; subst hEq; rfl
        satApp := by rintro f t a (h | h) <;> cases h <;> rfl
        satLin := fun c hc => by
          have hmem : (![1, 2, 5, 1] : Fin 4 → ℝ) ∈ W := by
            change (5 : ℝ) = 2 * 2 + 1; norm_num
          simpa using hc ![1, 2, 5, 1] hmem
        satLo := by
          intro v r hlo
          fin_cases v <;> cases hlo
          · change (0 : ℝ) ≤ 1; norm_num
          · change (0 : ℝ) ≤ 1; norm_num
        satHi := by
          intro v r hhi
          fin_cases v <;> cases hhi
          · change (1 : ℝ) ≤ 2; norm_num
          · change (1 : ℝ) ≤ 5; norm_num }
    let M₂ : EUFLRAModel E W B (OrderRingHom.id ℝ) :=
      { val := ![1, 2, 5, 4]
        interp := fun f _ => match f with | 0 => 1 | 1 => 2
        satEq := fun u v huv => by have hEq : u = v := huv; subst hEq; rfl
        satApp := by rintro f t a (h | h) <;> cases h <;> rfl
        satLin := fun c hc => by
          have hmem : (![1, 2, 5, 4] : Fin 4 → ℝ) ∈ W := by
            change (5 : ℝ) = 2 * 2 + 1; norm_num
          simpa using hc ![1, 2, 5, 4] hmem
        satLo := by
          intro v r hlo
          fin_cases v <;> cases hlo
          · change (0 : ℝ) ≤ 1; norm_num
          · change (0 : ℝ) ≤ 4; norm_num
        satHi := by
          intro v r hhi
          fin_cases v <;> cases hhi
          · change (1 : ℝ) ≤ 2; norm_num
          · change (4 : ℝ) ≤ 5; norm_num }
    have h1 := eufLraDerives_sound_real hs M₁
    have h2 := eufLraDerives_sound_real hs M₂
    have hsame : s.eval (RingHom.id ℝ) M₁.interp = s.eval (RingHom.id ℝ) M₂.interp := rfl
    have heq : (1 : ℝ) = 4 := by
      change M₁.val 3 = M₂.val 3
      rw [h1, h2, hsame]
    norm_num at heq

end Papers.arxiv_2504_16536
