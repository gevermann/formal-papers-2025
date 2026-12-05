module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Semantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Gluing Lemma and 1-Satisfiability in Gödel Logics

This module formalizes Section 3 (`Toward Satisfiability and the Gluing Lemma`,
`main.tex:682-777`) of `arXiv:2512.05772`.

## Main definitions

* `glue`: the gluing function `g_ω(x) = x` if `x ≤ ω` else `1`.
* `GInterp.glue`: glued `V`-interpretation `I_ω`.
* `IsIsolatedAboveIn`: isolation from above of a cutoff point `ω` in `V`.
* `ClassicalSat`: classical satisfiability (`Sat₁` in `VFin 2 = {0, 1}`).

## Main results

* `eval_glue_of_isAllFree`: Gluing lemma for `∀`-free formulas (Lemma 1, `l - 2.1`,
  `main.tex:689-731`).
* `eval_glue_of_isIsolatedAbove`, `forall_eval_glue_iff_isIsolatedAbove`: full gluing lemma
  holds for all formulas iff `ω` is isolated from above in `V` (`main.tex:733-734`).
* `sat₁_iff_classical_of_isQF`, `sat₁_iff_classical_of_zero_isolated`,
  `sat₁_iff_classical_of_isPrenex`, `sat₁_iff_classical_of_isAllFree`: all four parts of
  Theorem 2 (`p - 2.1`, `main.tex:737-749`), plus sharpness when `0` is not isolated.
* `eval_glue_of_finite`: Gluing lemma holds for all finite Gödel logics (Lemma 2,
  `main.tex:751-756`).
* `eval_glue_VUp`, `goedelLogic_VUp_eq_iInter_VFin`: `G_↑ = ⋂_{m ≥ 2} G_m` and full gluing for
  `G_↑` (Proposition 3, `p - 2.2`, `main.tex:760-769`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v w

/-! ### The gluing function and its algebraic/order properties -/

/-- Gluing cutoff function `g_ω(x) = if x ≤ ω then x else 1` (`main.tex:692-693`). -/
noncomputable def glue (ω x : ℝ) : ℝ :=
  if x ≤ ω then x else 1

theorem glue_of_le {ω x : ℝ} (h : x ≤ ω) : glue ω x = x := by
  simp [glue, h]

theorem glue_of_gt {ω x : ℝ} (h : ω < x) : glue ω x = 1 := by
  simp [glue, not_le.mpr h]

theorem glue_mem {V : GoedelSet} {ω x : ℝ} (hx : x ∈ V) : glue ω x ∈ V := by
  unfold glue
  split_ifs
  · exact hx
  · exact V.one_mem

theorem glue_zero {ω : ℝ} (hω : 0 ≤ ω) : glue ω 0 = 0 :=
  glue_of_le hω

theorem glue_one (ω : ℝ) : glue ω 1 = 1 := by
  unfold glue
  split_ifs <;> rfl

theorem le_glue {ω x : ℝ} (hx : x ≤ 1) : x ≤ glue ω x := by
  unfold glue
  split_ifs
  · exact le_rfl
  · exact hx

theorem glue_le_one {ω x : ℝ} (hx : x ≤ 1) : glue ω x ≤ 1 := by
  unfold glue
  split_ifs
  · exact hx
  · exact le_rfl

theorem glue_mono {ω x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) : glue ω x ≤ glue ω y := by
  unfold glue
  split_ifs with hx hy'
  · exact hxy
  · linarith
  · exfalso; linarith
  · exact le_rfl

theorem glue_min {ω x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    glue ω (min x y) = min (glue ω x) (glue ω y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (glue_mono h hy)]
  · rw [min_eq_right h, min_eq_right (glue_mono h hx)]

theorem glue_max {ω x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    glue ω (max x y) = max (glue ω x) (glue ω y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (glue_mono h hy)]
  · rw [max_eq_left h, max_eq_left (glue_mono h hx)]

theorem glue_goedelImp {ω x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    glue ω (goedelImp x y) = goedelImp (glue ω x) (glue ω y) := by
  by_cases hxy : x ≤ y
  · rw [goedelImp_of_le hxy, glue_one ω, goedelImp_of_le (glue_mono hxy hy)]
  · have hgt : y < x := lt_of_not_ge hxy
    rw [goedelImp_of_gt hgt]
    by_cases hyω : y ≤ ω
    · rw [glue_of_le hyω]
      by_cases hxω : x ≤ ω
      · rw [glue_of_le hxω, goedelImp_of_gt hgt]
      · rw [glue_of_gt (lt_of_not_ge hxω)]
        have hy1 : y < 1 := lt_of_lt_of_le hgt hx
        rw [goedelImp_of_gt hy1]
    · have hygt : ω < y := lt_of_not_ge hyω
      have hxgt : ω < x := lt_trans hygt hgt
      rw [glue_of_gt hygt, glue_of_gt hxgt, goedelImp_of_le le_rfl]

theorem glue_sSup {V : GoedelSet} {ι : Type*} [Nonempty ι] {ω : ℝ} {f : ι → ℝ}
    (hf : ∀ i, f i ∈ V) :
    glue ω (sSup (Set.range f)) = sSup (Set.range fun i ↦ glue ω (f i)) := by
  have hbdd_f : BddAbove (Set.range f) := V.bddAbove_range hf
  have hbdd_g : BddAbove (Set.range fun i ↦ glue ω (f i)) :=
    V.bddAbove_range (fun i ↦ glue_mem (hf i))
  by_cases hle : sSup (Set.range f) ≤ ω
  · rw [glue_of_le hle]
    have hfun : (fun i ↦ glue ω (f i)) = f := by
      funext i
      exact glue_of_le (le_trans (le_csSup hbdd_f (Set.mem_range_self i)) hle)
    rw [hfun]
  · have hgt : ω < sSup (Set.range f) := lt_of_not_ge hle
    rw [glue_of_gt hgt]
    have hex : ∃ i, ω < f i := by
      by_contra hall
      push Not at hall
      have hsup_le : sSup (Set.range f) ≤ ω :=
        csSup_le (Set.range_nonempty f) (by rintro _ ⟨i, rfl⟩; exact hall i)
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    apply le_antisymm
    · have h1 : glue ω (f i₀) = 1 := glue_of_gt hi₀
      exact h1 ▸ le_csSup hbdd_g (Set.mem_range_self i₀)
    · exact csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨i, rfl⟩; exact glue_le_one (V.le_one (hf i)))

theorem glue_sInf_le {V : GoedelSet} {ι : Type*} [Nonempty ι] {ω : ℝ} {f : ι → ℝ}
    (hf : ∀ i, f i ∈ V) :
    glue ω (sInf (Set.range f)) ≤ sInf (Set.range fun i ↦ glue ω (f i)) := by
  have hbdd_f : BddBelow (Set.range f) := V.bddBelow_range hf
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  exact glue_mono (csInf_le hbdd_f (Set.mem_range_self i)) (V.le_one (hf i))

theorem glue_sInf_of_ne {V : GoedelSet} {ι : Type*} [Nonempty ι] {ω : ℝ} {f : ι → ℝ}
    (hf : ∀ i, f i ∈ V) (hne : sInf (Set.range f) ≠ ω) :
    glue ω (sInf (Set.range f)) = sInf (Set.range fun i ↦ glue ω (f i)) := by
  have hbdd_f : BddBelow (Set.range f) := V.bddBelow_range hf
  have hbdd_g : BddBelow (Set.range fun i ↦ glue ω (f i)) :=
    V.bddBelow_range (fun i ↦ glue_mem (hf i))
  apply le_antisymm (glue_sInf_le hf)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [glue_of_le (le_of_lt hlt)]
    by_contra hgt'
    push Not at hgt'
    set m := min ω (sInf (Set.range fun i ↦ glue ω (f i)))
    have hlt_m : sInf (Set.range f) < m := lt_min hlt hgt'
    have hex : ∃ i, f i < m := by
      by_contra hall
      push Not at hall
      have hge : m ≤ sInf (Set.range f) :=
        le_csInf (Set.range_nonempty f) (by rintro _ ⟨i, rfl⟩; exact hall i)
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hi₀_le : f i₀ ≤ ω := le_of_lt (lt_of_lt_of_le hi₀ (min_le_left _ _))
    have hgi₀ : glue ω (f i₀) = f i₀ := glue_of_le hi₀_le
    have hinf_le : sInf (Set.range fun i ↦ glue ω (f i)) ≤ f i₀ :=
      hgi₀ ▸ csInf_le hbdd_g (Set.mem_range_self i₀)
    have hlt_inf : f i₀ < sInf (Set.range fun i ↦ glue ω (f i)) :=
      lt_of_lt_of_le hi₀ (min_le_right _ _)
    linarith
  · rw [glue_of_gt hgt]
    exact V.le_one (V.sInf_range_mem (fun i ↦ glue_mem (hf i)))

/-- `ω` is isolated from above in `V` if there is a positive gap above `ω` in `V`
(`main.tex:733-734`). -/
def IsIsolatedAboveIn (V : GoedelSet) (ω : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ V, ω < y → ω + δ ≤ y

theorem isIsolatedIn_zero_iff_isIsolatedAboveIn (V : GoedelSet) :
    IsIsolatedIn V 0 ↔ IsIsolatedAboveIn V 0 := by
  rw [isIsolatedIn_zero_iff]
  simp [IsIsolatedAboveIn]

theorem glue_sInf_of_isIsolatedAbove {V : GoedelSet} {ι : Type*} [Nonempty ι] {ω : ℝ} {f : ι → ℝ}
    (hf : ∀ i, f i ∈ V) (hiso : IsIsolatedAboveIn V ω) :
    glue ω (sInf (Set.range f)) = sInf (Set.range fun i ↦ glue ω (f i)) := by
  by_cases heq : sInf (Set.range f) = ω
  · rcases hiso with ⟨δ, hδ, hgap⟩
    have hbdd_g : BddBelow (Set.range fun i ↦ glue ω (f i)) :=
      V.bddBelow_range (fun i ↦ glue_mem (hf i))
    have hex : ∃ i, f i ≤ ω := by
      by_contra hall
      push Not at hall
      have hge : ω + δ ≤ sInf (Set.range f) :=
        le_csInf (Set.range_nonempty f) (by rintro _ ⟨i, rfl⟩; exact hgap (f i) (hf i) (hall i))
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hfi₀_ge : ω ≤ f i₀ := heq ▸ csInf_le (V.bddBelow_range hf) (Set.mem_range_self i₀)
    have hfi₀_eq : f i₀ = ω := le_antisymm hi₀ hfi₀_ge
    apply le_antisymm (glue_sInf_le hf)
    rw [heq, glue_of_le le_rfl]
    have hgi₀ : glue ω (f i₀) = ω := hfi₀_eq ▸ glue_of_le le_rfl
    calc sInf (Set.range fun i ↦ glue ω (f i)) ≤ glue ω (f i₀) :=
          csInf_le hbdd_g (Set.mem_range_self i₀)
      _ = ω := hgi₀
  · exact glue_sInf_of_ne hf heq

/-! ### Glued interpretation and the Gluing Lemma (Lemma 1, `l - 2.1`, `main.tex:689-735`) -/

namespace GInterp

variable {L : Language.{u, v}} {V : GoedelSet} {M : Type w} {α : Type*}

/-- The glued interpretation `I_ω` (Lemma 1, `main.tex:690-695`): keeps function interpretations
unchanged and maps atomic truth values `x` to `glue ω x`. -/
noncomputable def glue (I : GInterp L V M) (ω : ℝ) : GInterp L V M where
  funMap := I.funMap
  relMap R xs := Papers.arxiv_2512_05772.glue ω (I.relMap R xs)
  relMap_mem R xs := glue_mem (I.relMap_mem R xs)

theorem realizeTerm_glue (I : GInterp L V M) (ω : ℝ) (v : α → M) :
    ∀ t : L.Term α, (I.glue ω).realizeTerm v t = I.realizeTerm v t
  | .var _ => by simp [realizeTerm_var]
  | .func f ts => by
    simp only [realizeTerm_func, GInterp.glue]
    congr 1; funext i; exact I.realizeTerm_glue ω v (ts i)

/-- **Lemma 1 (Gluing lemma for formulas with `∃`)** (`l - 2.1`, `main.tex:689-731`):
for any `ω ∈ [0, 1]` and any `∀`-free formula `φ`, `I_ω(φ) = glue ω (I(φ))`. -/
theorem eval_glue_of_isAllFree [Nonempty M] (I : GInterp L V M) {ω : ℝ}
    (hω0 : 0 ≤ ω) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) {φ : GFormula L α n},
      φ.IsAllFree → (I.glue ω).eval v xs φ = Papers.arxiv_2512_05772.glue ω (I.eval v xs φ)
  | _, _, _, .bot, _ => by simp [eval_bot, glue_zero hω0]
  | _, v, xs, .rel R ts, _ => by
    simp only [eval_rel, GInterp.glue]
    congr 2; funext i; exact I.realizeTerm_glue ω (Sum.elim v xs) (ts i)
  | _, v, xs, .and φ ψ, h => by
    simp only [eval_and, eval_glue_of_isAllFree I hω0 v xs (GFormula.isAllFree_and_iff.mp h).1,
      eval_glue_of_isAllFree I hω0 v xs (GFormula.isAllFree_and_iff.mp h).2]
    exact (glue_min (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .or φ ψ, h => by
    simp only [eval_or, eval_glue_of_isAllFree I hω0 v xs (GFormula.isAllFree_or_iff.mp h).1,
      eval_glue_of_isAllFree I hω0 v xs (GFormula.isAllFree_or_iff.mp h).2]
    exact (glue_max (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .imp φ ψ, h => by
    simp only [eval_imp, eval_glue_of_isAllFree I hω0 v xs (GFormula.isAllFree_imp_iff.mp h).1,
      eval_glue_of_isAllFree I hω0 v xs (GFormula.isAllFree_imp_iff.mp h).2]
    exact (glue_goedelImp (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, _, _, .all φ, h => False.elim (GFormula.not_isAllFree_all φ h)
  | _, v, xs, .ex φ, h => by
    simp only [eval_ex]
    have hfun : (fun u : M ↦ (I.glue ω).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ Papers.arxiv_2512_05772.glue ω (I.eval v (Fin.snoc xs u) φ) := by
      funext u; exact eval_glue_of_isAllFree I hω0 v (Fin.snoc xs u)
        (GFormula.isAllFree_ex_iff.mp h)
    rw [hfun]
    exact (glue_sSup (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)).symm

/-- **Full gluing lemma when `ω` is isolated from above** (`main.tex:733-734`):
if `0 ≤ ω` is isolated from above in `V`, then `I_ω(φ) = glue ω (I(φ))` for ALL formulas. -/
theorem eval_glue_of_isIsolatedAbove [Nonempty M] (I : GInterp L V M) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hiso : IsIsolatedAboveIn V ω) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n),
      (I.glue ω).eval v xs φ = Papers.arxiv_2512_05772.glue ω (I.eval v xs φ)
  | _, _, _, .bot => by simp [eval_bot, glue_zero hω0]
  | _, v, xs, .rel R ts => by
    simp only [eval_rel, GInterp.glue]
    congr 2; funext i; exact I.realizeTerm_glue ω (Sum.elim v xs) (ts i)
  | _, v, xs, .and φ ψ => by
    simp only [eval_and, eval_glue_of_isIsolatedAbove I hω0 hiso v xs φ,
      eval_glue_of_isIsolatedAbove I hω0 hiso v xs ψ]
    exact (glue_min (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .or φ ψ => by
    simp only [eval_or, eval_glue_of_isIsolatedAbove I hω0 hiso v xs φ,
      eval_glue_of_isIsolatedAbove I hω0 hiso v xs ψ]
    exact (glue_max (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .imp φ ψ => by
    simp only [eval_imp, eval_glue_of_isIsolatedAbove I hω0 hiso v xs φ,
      eval_glue_of_isIsolatedAbove I hω0 hiso v xs ψ]
    exact (glue_goedelImp (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .all φ => by
    simp only [eval_all]
    have hfun : (fun u : M ↦ (I.glue ω).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ Papers.arxiv_2512_05772.glue ω (I.eval v (Fin.snoc xs u) φ) := by
      funext u; exact eval_glue_of_isIsolatedAbove I hω0 hiso v (Fin.snoc xs u) φ
    rw [hfun]
    exact (glue_sInf_of_isIsolatedAbove (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ) hiso).symm
  | _, v, xs, .ex φ => by
    simp only [eval_ex]
    have hfun : (fun u : M ↦ (I.glue ω).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ Papers.arxiv_2512_05772.glue ω (I.eval v (Fin.snoc xs u) φ) := by
      funext u; exact eval_glue_of_isIsolatedAbove I hω0 hiso v (Fin.snoc xs u) φ
    rw [hfun]
    exact (glue_sSup (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)).symm

/-- Gluing lemma when `ω` is never hit by any universal subformula (used for uncountable cutoff
gluing in completeness proofs). -/
theorem eval_glue_of_forall_ne [Nonempty M] (I : GInterp L V M) {ω : ℝ}
    (hω0 : 0 ≤ ω)
    (hne : ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (ψ : GFormula L α (n + 1)),
      I.eval v xs ψ.all ≠ ω) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n),
      (I.glue ω).eval v xs φ = Papers.arxiv_2512_05772.glue ω (I.eval v xs φ)
  | _, _, _, .bot => by simp [eval_bot, glue_zero hω0]
  | _, v, xs, .rel R ts => by
    simp only [eval_rel, GInterp.glue]
    congr 2; funext i; exact I.realizeTerm_glue ω (Sum.elim v xs) (ts i)
  | _, v, xs, .and φ ψ => by
    simp only [eval_and, eval_glue_of_forall_ne I hω0 hne v xs φ,
      eval_glue_of_forall_ne I hω0 hne v xs ψ]
    exact (glue_min (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .or φ ψ => by
    simp only [eval_or, eval_glue_of_forall_ne I hω0 hne v xs φ,
      eval_glue_of_forall_ne I hω0 hne v xs ψ]
    exact (glue_max (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .imp φ ψ => by
    simp only [eval_imp, eval_glue_of_forall_ne I hω0 hne v xs φ,
      eval_glue_of_forall_ne I hω0 hne v xs ψ]
    exact (glue_goedelImp (I.eval_le_one v xs φ) (I.eval_le_one v xs ψ)).symm
  | _, v, xs, .all φ => by
    simp only [eval_all]
    have hfun : (fun u : M ↦ (I.glue ω).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ Papers.arxiv_2512_05772.glue ω (I.eval v (Fin.snoc xs u) φ) := by
      funext u; exact eval_glue_of_forall_ne I hω0 hne v (Fin.snoc xs u) φ
    rw [hfun]
    have hne' : sInf (Set.range fun u ↦ I.eval v (Fin.snoc xs u) φ) ≠ ω := by
      simpa [eval_all] using hne v xs φ
    exact (glue_sInf_of_ne (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ) hne').symm
  | _, v, xs, .ex φ => by
    simp only [eval_ex]
    have hfun : (fun u : M ↦ (I.glue ω).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ Papers.arxiv_2512_05772.glue ω (I.eval v (Fin.snoc xs u) φ) := by
      funext u; exact eval_glue_of_forall_ne I hω0 hne v (Fin.snoc xs u) φ
    rw [hfun]
    exact (glue_sSup (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)).symm

/-- **Prenex gluing inequality** (proof of Theorem 2(3), `main.tex:746`):
for any prenex formula `φ` and `0 ≤ ω`, gluing cannot decrease truth:
`glue ω (I(φ)) ≤ I_ω(φ)`. -/
theorem glue_le_eval_glue_of_isPrenex [Nonempty M] (I : GInterp L V M) {ω : ℝ}
    (hω0 : 0 ≤ ω) {n : ℕ} (v : α → M) (xs : Fin n → M) {φ : GFormula L α n}
    (hp : φ.IsPrenex) :
    Papers.arxiv_2512_05772.glue ω (I.eval v xs φ) ≤ (I.glue ω).eval v xs φ := by
  induction hp with
  | of_isQF hqf =>
    exact le_of_eq (I.eval_glue_of_isAllFree hω0 v xs hqf.isAllFree).symm
  | @all k ψ _ ih =>
    simp only [eval_all]
    refine le_trans (glue_sInf_le (fun u ↦ I.eval_mem v (Fin.snoc xs u) ψ)) ?_
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact le_trans (csInf_le (V.bddBelow_range (fun w ↦ glue_mem (I.eval_mem v (Fin.snoc xs w) ψ)))
      (Set.mem_range_self u)) (ih (Fin.snoc xs u))
  | @ex k ψ _ ih =>
    simp only [eval_ex]
    rw [glue_sSup (fun u ↦ I.eval_mem v (Fin.snoc xs u) ψ)]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact le_trans (ih (Fin.snoc xs u))
      (le_csSup (V.bddAbove_range (fun w ↦ (I.glue ω).eval_mem v (Fin.snoc xs w) ψ))
        (Set.mem_range_self u))

/-- Gluing at `ω = 0` yields a `{0, 1}`-valued (`VFin 2`) classical interpretation. -/
noncomputable def toClassical (I : GInterp L V M) : GInterp L (VFin 2 (le_refl 2)) M where
  funMap := I.funMap
  relMap R xs := Papers.arxiv_2512_05772.glue 0 (I.relMap R xs)
  relMap_mem R xs := by
    rw [mem_VFin_two_iff]
    unfold Papers.arxiv_2512_05772.glue
    have hnn := V.nonneg (I.relMap_mem R xs)
    split_ifs with h
    · left; linarith
    · right; rfl

theorem eval_toClassical [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α n) :
    I.toClassical.eval v xs φ = (I.glue 0).eval v xs φ := by
  have hsub : (VFin 2 (le_refl 2) : Set ℝ) ⊆ V := VFin_two_subset V
  have hcast : I.toClassical.castSubset hsub = I.glue 0 := by
    ext n f xs
    · exact castSubset_funMap hsub I.toClassical f xs
    · exact castSubset_relMap hsub I.toClassical f xs
  rw [← eval_castSubset hsub I.toClassical v xs φ, hcast]

end GInterp

/-! ### Exact characterization of the full gluing lemma (`main.tex:733-734`) -/

/-- The full gluing lemma holds for all formulas at `ω ∈ [0, 1]` iff `ω` is isolated from above
in `V` (`main.tex:733-734`, assuming `L` has a unary relation symbol). -/
theorem forall_eval_glue_iff_isIsolatedAbove {L : Language.{u, v}} (P : L.Relations 1)
    {V : GoedelSet} {ω : ℝ} (hω0 : 0 ≤ ω) :
    (∀ (M : Type (max u v)) [Nonempty M] (I : GInterp L V M) (φ : GSentence L),
      (I.glue ω).evalSentence φ = glue ω (I.evalSentence φ)) ↔ IsIsolatedAboveIn V ω := by
  constructor
  · intro hall
    by_contra hnot
    unfold IsIsolatedAboveIn at hnot
    push Not at hnot
    have hchoose : ∀ k : ℕ, ∃ y ∈ V, ω < y ∧ y < ω + (1 : ℝ) / ((k : ℝ) + 1) :=
      fun k ↦ hnot ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
    choose seq hseqV hseq_gt hseq_lt using hchoose
    have hω_lt1 : ω < 1 := lt_of_lt_of_le (hseq_gt 0) (V.le_one (hseqV 0))
    let I : GInterp L V (ULift.{max u v} ℕ) :=
      { funMap := fun _ _ ↦ ⟨0⟩
        relMap := fun {k} _ args ↦
          if hk : k = 1 then seq (args ⟨0, by omega⟩).down else 0
        relMap_mem := fun {k} _ args ↦ by
          split_ifs
          · exact hseqV _
          · exact V.zero_mem }
    let φ : GSentence L := GFormula.all (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1))))
    have heq := hall (ULift.{max u v} ℕ) I φ
    have h0 : ∀ u : ULift.{max u v} ℕ,
        Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u (0 : Fin 1) = u :=
      fun u ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) u Fin.elim0
    have hI_val : I.evalSentence φ = ω := by
      rw [GInterp.evalSentence_eq]
      simp only [φ, GInterp.eval_all, GInterp.eval_rel,
        GInterp.realizeTerm_var, Sum.elim_inr, h0, I, dite_true]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        set d := sInf (Set.range fun u : ULift.{max u v} ℕ ↦ seq u.down) - ω
        have hd : 0 < d := by linarith
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
        have hle := csInf_le (V.bddBelow_range (fun u : ULift.{max u v} ℕ ↦ hseqV u.down))
          (Set.mem_range_self (⟨N⟩ : ULift.{max u v} ℕ))
        have hinv : (1 : ℝ) / ((N : ℝ) + 1) < d := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hd).mp hN
          linarith
        linarith [hseq_lt N]
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩; exact le_of_lt (hseq_gt u.down)
    have hIg_val : (I.glue ω).evalSentence φ = 1 := by
      rw [GInterp.evalSentence_eq]
      simp only [φ, GInterp.eval_all, GInterp.eval_rel, GInterp.glue,
        GInterp.realizeTerm_var, Sum.elim_inr, h0, I, dite_true]
      have hconst : (fun u : ULift.{max u v} ℕ ↦ glue ω (seq u.down)) = fun _ ↦ 1 := by
        funext u; exact glue_of_gt (hseq_gt u.down)
      rw [hconst, Set.range_const, csInf_singleton]
    rw [hIg_val, hI_val, glue_of_le le_rfl] at heq
    linarith
  · intro hiso M _ I φ
    rw [GInterp.evalSentence_eq, GInterp.evalSentence_eq]
    exact I.eval_glue_of_isIsolatedAbove hω0 hiso Empty.elim Fin.elim0 φ

/-! ### Theorem 2 (`p - 2.1`, `main.tex:737-749`): 1-satisfiability vs classical satisfiability -/

section SatCoincidence

variable {L : Language.{u, v}}

/-- Classical satisfiability: 1-satisfiability over the two-element truth-value set `{0, 1}`. -/
abbrev ClassicalSat (φ : GSentence L) : Prop :=
  Sat₁ (VFin 2 (le_refl 2)) φ

theorem sat₁_of_classicalSat (V : GoedelSet) {φ : GSentence L} (h : ClassicalSat φ) :
    Sat₁ V φ :=
  sat₁_mono (VFin_two_subset V) h

/-- **Theorem 2(4)** (`p - 2.1`, `main.tex:742`): for any Gödel set `V` and any existential
(`∀`-free) sentence `φ`, 1-satisfiability in `G_V` coincides with classical satisfiability. -/
theorem sat₁_iff_classical_of_isAllFree (V : GoedelSet) {φ : GSentence L} (hφ : φ.IsAllFree) :
    Sat₁ V φ ↔ ClassicalSat φ := by
  refine ⟨fun h ↦ ?_, sat₁_of_classicalSat V⟩
  rcases (sat₁_iff V φ).mp h with ⟨M, hM, I, hI⟩
  refine (sat₁_iff _ φ).mpr ⟨M, hM, I.toClassical, ?_⟩
  rw [GInterp.evalSentence_eq, I.eval_toClassical,
    I.eval_glue_of_isAllFree le_rfl _ _ hφ, ← GInterp.evalSentence_eq, hI, glue_one 0]

/-- **Theorem 2(1)** (`p - 2.1`, `main.tex:739`): for any Gödel set `V` and any quantifier-free
(propositional) sentence `φ`, 1-satisfiability in `G_V` coincides with classical satisfiability. -/
theorem sat₁_iff_classical_of_isQF (V : GoedelSet) {φ : GSentence L} (hφ : φ.IsQF) :
    Sat₁ V φ ↔ ClassicalSat φ :=
  sat₁_iff_classical_of_isAllFree V hφ.isAllFree

/-- **Theorem 2(2)** (`p - 2.1`, `main.tex:740`): if `0` is isolated in `V`, then 1-satisfiability
in `G_V` coincides with classical satisfiability for ALL first-order sentences. -/
theorem sat₁_iff_classical_of_zero_isolated {V : GoedelSet} (hiso : IsIsolatedIn V 0)
    (φ : GSentence L) : Sat₁ V φ ↔ ClassicalSat φ := by
  refine ⟨fun h ↦ ?_, sat₁_of_classicalSat V⟩
  rcases (sat₁_iff V φ).mp h with ⟨M, hM, I, hI⟩
  have hiso' : IsIsolatedAboveIn V 0 := (isIsolatedIn_zero_iff_isIsolatedAboveIn V).mp hiso
  refine (sat₁_iff _ φ).mpr ⟨M, hM, I.toClassical, ?_⟩
  rw [GInterp.evalSentence_eq, I.eval_toClassical,
    I.eval_glue_of_isIsolatedAbove le_rfl hiso' _ _ φ, ← GInterp.evalSentence_eq, hI, glue_one 0]

/-- **Theorem 2(3)** (`p - 2.1`, `main.tex:741`): for any Gödel set `V` and any prenex sentence
`φ`, 1-satisfiability in `G_V` coincides with classical satisfiability. -/
theorem sat₁_iff_classical_of_isPrenex (V : GoedelSet) {φ : GSentence L} (hφ : φ.IsPrenex) :
    Sat₁ V φ ↔ ClassicalSat φ := by
  refine ⟨fun h ↦ ?_, sat₁_of_classicalSat V⟩
  rcases (sat₁_iff V φ).mp h with ⟨M, hM, I, hI⟩
  refine (sat₁_iff _ φ).mpr ⟨M, hM, I.toClassical, ?_⟩
  rw [GInterp.evalSentence_eq, I.eval_toClassical]
  have hge := I.glue_le_eval_glue_of_isPrenex le_rfl Empty.elim Fin.elim0 hφ
  have h1 : glue 0 (I.eval Empty.elim Fin.elim0 φ) = 1 := by
    rw [← GInterp.evalSentence_eq, hI, glue_one 0]
  exact le_antisymm ((I.glue 0).eval_le_one _ _ _) (h1 ▸ hge)

/-- Sharpness witness for Theorem 2(2): the monadic sentence `(¬∀x P(x)) ∧ (∀x ¬¬P(x))` is
1-satisfiable in `G_V` whenever `0` is NOT isolated in `V`, yet is never classically satisfiable. -/
def nonIsolatedWitnessFormula (P : L.Relations 1) : GSentence L :=
  let px : GFormula L Empty 1 := GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1)))
  px.all.neg.and px.neg.neg.all

theorem not_classicalSat_nonIsolatedWitnessFormula (P : L.Relations 1) :
    ¬ClassicalSat (nonIsolatedWitnessFormula P) := by
  rw [ClassicalSat, sat₁_iff]
  rintro ⟨M, _, I, hI⟩
  rw [GInterp.evalSentence_eq] at hI
  simp only [nonIsolatedWitnessFormula, GInterp.eval_and_eq_one_iff] at hI
  rcases hI with ⟨h1, h2⟩
  rw [GInterp.eval_all_eq_one_iff] at h2
  have hpos : ∀ u : M, I.eval Empty.elim (Fin.snoc Fin.elim0 u)
      (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1)))) = 1 := by
    intro u
    have hu := h2 u
    simp only [GInterp.eval_neg] at hu
    have hmem := I.eval_mem Empty.elim (Fin.snoc Fin.elim0 u)
      (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1))))
    rw [mem_VFin_two_iff] at hmem
    rcases hmem with h0 | h1'
    · simp [h0] at hu
    · exact h1'
  have hall1 : I.eval Empty.elim Fin.elim0
      (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1)))).all = 1 :=
    (I.eval_all_eq_one_iff _ _ _).mpr hpos
  rw [GInterp.eval_neg, hall1] at h1
  norm_num at h1

theorem sat₁_nonIsolatedWitnessFormula_of_not_zero_isolated (P : L.Relations 1)
    {V : GoedelSet} (hnot : ¬IsIsolatedIn V 0) :
    Sat₁ V (nonIsolatedWitnessFormula P) := by
  rw [sat₁_iff]
  rw [isIsolatedIn_zero_iff] at hnot
  push Not at hnot
  have hchoose : ∀ k : ℕ, ∃ y ∈ V, 0 < y ∧ y < (1 : ℝ) / ((k : ℝ) + 1) :=
    fun k ↦ hnot ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
  choose seq hseqV hseq_pos hseq_lt using hchoose
  let I : GInterp L V (ULift.{max u v} ℕ) :=
    { funMap := fun _ _ ↦ ⟨0⟩
      relMap := fun {k} _ args ↦
        if hk : k = 1 then seq (args ⟨0, by omega⟩).down else 0
      relMap_mem := fun {k} _ args ↦ by
        split_ifs
        · exact hseqV _
        · exact V.zero_mem }
  refine ⟨ULift.{max u v} ℕ, ⟨⟨0⟩⟩, I, ?_⟩
  have h0 : ∀ u : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) u Fin.elim0
  rw [GInterp.evalSentence_eq]
  simp only [nonIsolatedWitnessFormula, GInterp.eval_and_eq_one_iff]
  constructor
  · rw [GInterp.eval_neg]
    have hinf : I.eval Empty.elim Fin.elim0
        (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1)))).all = 0 := by
      simp only [GInterp.eval_all, GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr,
        h0, I, dite_true]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        obtain ⟨N, hN⟩ := exists_nat_gt
          (1 / sInf (Set.range fun u : ULift.{max u v} ℕ ↦ seq u.down))
        have hle := csInf_le (V.bddBelow_range (fun u : ULift.{max u v} ℕ ↦ hseqV u.down))
          (Set.mem_range_self (⟨N⟩ : ULift.{max u v} ℕ))
        have hinv : (1 : ℝ) / ((N : ℝ) + 1) <
            sInf (Set.range fun u : ULift.{max u v} ℕ ↦ seq u.down) := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hgt).mp hN
          linarith
        linarith [hseq_lt N]
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩; exact le_of_lt (hseq_pos u.down)
    rw [hinf]; simp
  · rw [GInterp.eval_all_eq_one_iff]
    intro u
    simp only [GInterp.eval_neg, GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr,
      h0, I, dite_true]
    have hne : seq u.down ≠ 0 := ne_of_gt (hseq_pos u.down)
    simp [hne]

/-! ### Lemma 2 (`main.tex:751-756`) and Proposition 3 (`p - 2.2`, `main.tex:760-769`) -/

/-- Every `ω ∈ ℝ` is isolated from above in any finite Gödel set. -/
theorem isIsolatedAboveIn_of_finite {V : GoedelSet} (hfin : V.carrier.Finite) (ω : ℝ) :
    IsIsolatedAboveIn V ω := by
  classical
  let S : Finset ℝ := hfin.toFinset.filter (fun y ↦ ω < y)
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hmS : m ∈ S := S.min'_mem hne
    have hm_gt : ω < m := (Finset.mem_filter.mp hmS).2
    refine ⟨m - ω, by linarith, fun y hyV hygt ↦ ?_⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hyV, hygt⟩
    linarith [S.min'_le y hyS]
  · refine ⟨1, zero_lt_one, fun y hyV hygt ↦ ?_⟩
    exfalso
    exact hne ⟨y, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hyV, hygt⟩⟩

/-- **Lemma 2** (`main.tex:751-756`): the full gluing lemma holds for all finite Gödel logics. -/
theorem eval_glue_of_finite {V : GoedelSet} (hfin : V.carrier.Finite) {M : Type*} [Nonempty M]
    (I : GInterp L V M) {ω : ℝ} (hω0 : 0 ≤ ω) {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (φ : GFormula L α n) :
    (I.glue ω).eval v xs φ = glue ω (I.eval v xs φ) :=
  I.eval_glue_of_isIsolatedAbove hω0 (isIsolatedAboveIn_of_finite hfin ω) v xs φ

/-- Every `ω ∈ [0, 1]` is isolated from above in `V_↑`. -/
theorem isIsolatedAboveIn_VUp {ω : ℝ} (hω1 : ω ≤ 1) : IsIsolatedAboveIn VUp ω := by
  by_cases h1 : ω = 1
  · subst h1
    refine ⟨1, zero_lt_one, fun y hyV hygt ↦ ?_⟩
    linarith [VUp.le_one hyV]
  · have hlt1 : ω < 1 := lt_of_le_of_ne hω1 h1
    have hex : ∃ k : ℕ, ω < 1 - (1 : ℝ) / ((k : ℝ) + 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ω))
      refine ⟨N, ?_⟩
      have hpos : 0 < 1 - ω := by linarith
      have hinv : (1 : ℝ) / ((N : ℝ) + 1) < 1 - ω := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hN
        linarith
      linarith
    classical
    let k₀ := Nat.find hex
    have hk₀ : ω < 1 - (1 : ℝ) / ((k₀ : ℝ) + 1) := Nat.find_spec hex
    refine ⟨(1 - (1 : ℝ) / ((k₀ : ℝ) + 1)) - ω, by linarith, fun y hyV hygt ↦ ?_⟩
    rcases mem_VUp_iff.mp hyV with rfl | ⟨k, rfl⟩
    · have : (0 : ℝ) ≤ 1 / ((k₀ : ℝ) + 1) := by positivity
      linarith
    · have hge : k₀ ≤ k := Nat.find_min' hex hygt
      have hcast : ((k₀ : ℝ) + 1) ≤ ((k : ℝ) + 1) := by
        have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        linarith
      have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((k₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hcast
      linarith

/-- Full gluing lemma holds for `G_↑` (Proposition 3, `p - 2.2`, `main.tex:760-763`). -/
theorem eval_glue_VUp {M : Type*} [Nonempty M] (I : GInterp L VUp M) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (φ : GFormula L α n) :
    (I.glue ω).eval v xs φ = glue ω (I.eval v xs φ) :=
  I.eval_glue_of_isIsolatedAbove hω0 (isIsolatedAboveIn_VUp hω1) v xs φ

/-- **Proposition 3** (`p - 2.2`, `main.tex:760-769`): `G_↑ = ⋂_{m ≥ 2} G_m`, the intersection of
all finite-valued Gödel logics. -/
theorem goedelLogic_VUp_eq_iInter_VFin :
    GoedelLogic L VUp = ⋂ (m : ℕ) (hm : 2 ≤ m), GoedelLogic L (VFin m hm) := by
  ext φ
  simp only [Set.mem_iInter, mem_goedelLogic_iff]
  constructor
  · intro h m hm
    exact valid_anti (VFin_subset_VUp m hm) h
  · intro hall
    rw [valid_iff]
    intro M _ I
    by_contra hne
    have hmem : I.evalSentence φ ∈ VUp := by
      rw [GInterp.evalSentence_eq]; exact I.eval_mem Empty.elim Fin.elim0 φ
    rcases mem_VUp_iff.mp hmem with h1 | ⟨k, hk⟩
    · exact hne h1
    · set ω := 1 - (1 : ℝ) / ((k : ℝ) + 1)
      have hω0 : 0 ≤ ω := by
        have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hω1 : ω < 1 := by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hmem_fin : ∀ x ∈ VUp, glue ω x ∈ VFin (k + 2) (by omega) := by
        intro x hx
        unfold glue
        split_ifs with hle
        · rcases mem_VUp_iff.mp hx with rfl | ⟨j, rfl⟩
          · linarith
          · rw [mem_VFin_iff]
            right
            refine ⟨j, ?_, rfl⟩
            have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((j : ℝ) + 1) := by linarith
            have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) + 1 :=
              (one_div_le_one_div (by positivity) (by positivity)).mp hdiv
            have hj_nat : j ≤ k := Nat.cast_le.mp (show (j : ℝ) ≤ (k : ℝ) by linarith)
            omega
        · exact (VFin (k + 2) (by omega)).one_mem
      let Ifin : GInterp L (VFin (k + 2) (by omega)) M :=
        { funMap := I.funMap
          relMap := fun R xs ↦ glue ω (I.relMap R xs)
          relMap_mem := fun R xs ↦ hmem_fin _ (I.relMap_mem R xs) }
      have hcast : Ifin.castSubset (VFin_subset_VUp (k + 2) (by omega)) = I.glue ω := by
        ext n f xs
        · exact GInterp.castSubset_funMap _ Ifin f xs
        · exact GInterp.castSubset_relMap _ Ifin f xs
      have h1 := (valid_iff _ φ).mp (hall (k + 2) (by omega)) M Ifin
      have h2 : (I.glue ω).evalSentence φ = 1 := by
        rw [← hcast, GInterp.evalSentence_eq, GInterp.eval_castSubset, ← GInterp.evalSentence_eq]
        exact h1
      have h3 : (I.glue ω).evalSentence φ = glue ω (I.evalSentence φ) := by
        rw [GInterp.evalSentence_eq, GInterp.evalSentence_eq]
        exact eval_glue_VUp I hω0 (le_of_lt hω1) Empty.elim Fin.elim0 φ
      rw [h3, ← hk, glue_of_le le_rfl] at h2
      linarith

end SatCoincidence

end Papers.arxiv_2512_05772
