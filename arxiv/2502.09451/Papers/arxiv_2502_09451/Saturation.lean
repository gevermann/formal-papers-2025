module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Saturation.Basic
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import PaperLib.ModelTheory.Stability.Categoricity.Basic
public import Papers.arxiv_2502_09451.SaturatedUniqueness
public import Papers.arxiv_2502_09451.BoundedStructures
public import Papers.arxiv_2502_09451.CoherentDecomposition
public import Papers.arxiv_2502_09451.NeighborhoodTypes
public import Papers.arxiv_2502_09451.ComponentCounting
public import Papers.arxiv_2502_09451.RegularUltrapowers
public import Papers.arxiv_2502_09451.ElementaryExtensions

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Saturation of Ultrafilter Extensions and Regular Ultrapowers (Section 2.6)

Formalization of Theorem 2.14 (`sat`) and its Corollary (`main.tex:904`) from Section 2.6 of
Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`):
1. `thm_sat_ue`: for any almost bounded structure $\mathcal{A} = \langle A, R \rangle$, its
   ultrafilter extension $\mathcal{A}^{\mathrm{ue}}$ is
   $(2^{2^{\aleph_0}})$-saturated.
2. `thm_sat_ultrapower`: for any almost bounded structure $\mathcal{A} = \langle A, R \rangle$ and
   any $\kappa$-regular ultrafilter $\mathcal{D}$ ($\kappa \ge \aleph_0$), the ultrapower
   $\mathcal{A}^*$ is $(2^\kappa)$-saturated.
3. `isSaturated_nonempty_equiv_of_elementarilyEquivalent`: Chang–Keisler uniqueness of saturated
   models of the same cardinality via transfinite back-and-forth on $(\#M).\mathrm{ord}$.
4. `cor_countable_ultrapower_iso` and `cor_countable_ultrapower_iso_of_mk_eq`: if $\mathcal{A}$ is
   countable and almost bounded and $\mathcal{A}^*$ is a regular ultrapower over an index set $I$
   with $|I| \ge 2^{\aleph_0}$ (in particular $|I| = 2^{\aleph_0}$) and $|A^*| = |\mathrm{Uf}(A)|$,
   then $\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^*$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language SetRel

/-! ### Formula Translation Bridges between `Language.graph` and `decomposedLang` -/

section DecomposedFormulaBridge

/-- Translate a first-order graph formula $\varphi$ over free variables $\alpha$ into a formula in
`decomposedLang IInf` by adding constants for `IInf` and replacing $R(x, y)$ with
$S(x, y) \sqcup P(x, y)$. -/
def toDecomposedFormula (IInf : Type u) {α : Type*} (φ : Language.graph.Formula α) :
    (decomposedLang IInf).Formula α :=
  sharpFormula ((graphToGraphConstLHom IInf).onFormula φ)

lemma toDecomposedFormula_top (IInf : Type u) {α : Type*} :
    toDecomposedFormula IInf (⊤ : Language.graph.Formula α) = ⊤ :=
  rfl

lemma toDecomposedFormula_inf (IInf : Type u) {α : Type*} (φ ψ : Language.graph.Formula α) :
    toDecomposedFormula IInf (φ ⊓ ψ) =
      toDecomposedFormula IInf φ ⊓ toDecomposedFormula IInf ψ :=
  rfl

theorem realize_toDecomposedFormula_flat {A α : Type*} (R : SetRel A A)
    (φ : Language.graph.Formula α) (v : α → Ultrafilter A) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) (Ultrafilter A)
        (structFlat R) α (toDecomposedFormula (infDegreeNodes R) φ) v ↔
      @Formula.Realize Language.graph (Ultrafilter A)
        R.ultrafilterExtension.toGraphStructure α φ v := by
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  let _ : (graphConstLang (infDegreeNodes R)).Structure (Ultrafilter A) := graphConstFlat R
  have _ : @LHom.IsExpansionOn Language.graph (graphConstLang (infDegreeNodes R))
      (graphToGraphConstLHom (infDegreeNodes R)) (Ultrafilter A)
      R.ultrafilterExtension.toGraphStructure (graphConstFlat R) :=
    ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ by cases r; rfl⟩
  dsimp only [toDecomposedFormula]
  rw [lem_transfer_ue]
  exact @LHom.realize_onFormula Language.graph (graphConstLang (infDegreeNodes R))
    (Ultrafilter A) R.ultrafilterExtension.toGraphStructure α (graphConstFlat R)
    (graphToGraphConstLHom (infDegreeNodes R)) _ φ v

theorem realize_toDecomposedFormula_sharp {A I α : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (φ : Language.graph.Formula α) (v : α → Language.Ultrapower D A) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
        (structSharp R D) α (toDecomposedFormula (infDegreeNodes R) φ) v ↔
      @Formula.Realize Language.graph (Language.Ultrapower D A)
        (ultrapowerRel R D).toGraphStructure α φ v := by
  let _ : Language.graph.Structure (Language.Ultrapower D A) :=
    (ultrapowerRel R D).toGraphStructure
  let _ : (graphConstLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
    graphConstSharp R D
  have _ : @LHom.IsExpansionOn Language.graph (graphConstLang (infDegreeNodes R))
      (graphToGraphConstLHom (infDegreeNodes R)) (Language.Ultrapower D A)
      (ultrapowerRel R D).toGraphStructure (graphConstSharp R D) :=
    ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ by cases r; rfl⟩
  dsimp only [toDecomposedFormula]
  rw [lem_transfer_ultrapower]
  exact @LHom.realize_onFormula Language.graph (graphConstLang (infDegreeNodes R))
    (Language.Ultrapower D A) (ultrapowerRel R D).toGraphStructure α (graphConstSharp R D)
    (graphToGraphConstLHom (infDegreeNodes R)) _ φ v

end DecomposedFormulaBridge

/-! ### Countability of `decomposedLang` Formulas and Non-Diagonal Type Realization -/

section UltrapowerTypeHelpers

private instance instCountableDecomposedFunctions {IInf : Type u} [Finite IInf] (n : ℕ) :
    Countable ((decomposedLang IInf).Functions n) := by
  cases n with
  | zero =>
    change Countable IInf
    exact Finite.to_countable
  | succ _ => exact ⟨fun f ↦ PEmpty.elim f, fun f ↦ PEmpty.elim f⟩

private instance instCountableDecomposedRelations {IInf : Type u} (n : ℕ) :
    Countable ((decomposedLang IInf).Relations n) := by
  match n with
  | 2 =>
    change Countable DecomposedRel
    exact ⟨fun r ↦ match r with | .S_rel => 0 | .P_rel => 1,
      fun r₁ r₂ h ↦ by cases r₁ <;> cases r₂ <;> simp at h <;> rfl⟩
  | 0 | 1 | _ + 3 => exact ⟨fun r ↦ PEmpty.elim r, fun r ↦ PEmpty.elim r⟩

private lemma exists_nondiag_realize_of_notMem_range {A I : Type u} {R : SetRel A A}
    [Finite (infDegreeNodes R)] [Nonempty A] {D : Ultrafilter I} (hD : IsAlephOneIncomplete D)
    {N : Type u} (sN : (decomposedLang (infDegreeNodes R)).Structure N)
    (e : @Language.ElementaryEmbedding (decomposedLang (infDegreeNodes R))
      (Language.Ultrapower.{u, u} D A) N (structSharp R D) sN)
    {b : N} (hb : b ∉ Set.range e) :
    ∃ b₀ : Language.Ultrapower.{u, u} D A,
      (∀ c : A, b₀ ≠ Language.Ultrapower.const D c) ∧
      ∀ χ : (decomposedLang (infDegreeNodes R)).Formula (Fin 1),
        @Formula.Realize (decomposedLang (infDegreeNodes R)) N sN (Fin 1) χ ![b] →
          @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower.{u, u} D A)
            (structSharp R D) (Fin 1) χ ![b₀] := by
  classical
  let L_dec := decomposedLang (infDegreeNodes R)
  let _ : L_dec.Structure (Language.Ultrapower.{u, u} D A) := structSharp R D
  let _ : L_dec.Structure A := structCirc R
  let _ : L_dec.Structure N := sN
  let q_b : Set (L_dec.Formula (Fin 1)) :=
    {χ | @Formula.Realize L_dec N sN (Fin 1) χ ![b]}
  have hqb_count : q_b.Countable := Set.to_countable q_b
  obtain ⟨φ, hφ_surj⟩ := hqb_count.exists_eq_range ⟨⊤, by simp [q_b]⟩
  let Ψ : ℕ → L_dec.Formula (Fin 1) := fun n ↦
    BoundedFormula.iInf fun k : Fin (n + 1) ↦ φ k.1
  have hb_Ψ : ∀ n : ℕ, @Formula.Realize L_dec N sN (Fin 1) (Ψ n) ![b] := by
    intro n
    dsimp only [Ψ, Formula.Realize]
    rw [BoundedFormula.realize_iInf]
    intro k
    have hk : φ k.1 ∈ q_b := by rw [hφ_surj]; exact ⟨k.1, rfl⟩
    exact hk
  have hSol_inf : ∀ n : ℕ,
      {m : A | @Formula.Realize L_dec A (structCirc R) (Fin 1) (Ψ n) ![m]}.Infinite := by
    intro n hfin
    let F_sol : Finset A := hfin.toFinset
    let k : ℕ := F_sol.card
    let enumSol : Fin k ≃ F_sol := F_sol.equivFin.symm
    let noMoreThanKSent : L_dec.Sentence :=
      ∼(BoundedFormula.exs
        ((BoundedFormula.iInf fun p : Fin (k + 1) × Fin (k + 1) ↦
          if p.1 < p.2 then
            ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
          else ⊤) ⊓
         (BoundedFormula.iInf fun i : Fin (k + 1) ↦
          BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr i) (Ψ n))))
    have hsent_A : @Sentence.Realize L_dec A (structCirc R) noMoreThanKSent := by
      rw [Sentence.realize_not]
      change ¬ Formula.Realize (BoundedFormula.exs _) default
      rw [BoundedFormula.realize_exs]
      rintro ⟨g, hg⟩
      obtain ⟨h_inj, h_real⟩ := BoundedFormula.realize_inf.mp hg
      have hg_inj : Function.Injective g := by
        intro i j hij
        by_contra hne
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have h1 := BoundedFormula.realize_iInf.mp h_inj (i, j)
          simp only [hlt, ↓reduceIte, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h1
          exact h1 hij
        · exact hne rfl
        · have h1 := BoundedFormula.realize_iInf.mp h_inj (j, i)
          simp only [hgt, ↓reduceIte, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h1
          exact h1 hij.symm
      have hg_mem : ∀ i : Fin (k + 1), g i ∈ F_sol := by
        intro i
        rw [Set.Finite.mem_toFinset]
        have h1 := BoundedFormula.realize_iInf.mp h_real i
        rw [BoundedFormula.realize_relabel] at h1
        refine Eq.mp ?_ h1
        congr 1
        · ext j; fin_cases j; simp
        · ext (j : Fin 0); exact Fin.elim0 j
      let toF : Fin (k + 1) → F_sol := fun i ↦ ⟨g i, hg_mem i⟩
      have hcard := Fintype.card_le_of_injective toF fun i j h ↦ hg_inj (congrArg Subtype.val h)
      simp [k] at hcard
    have hsent_M : @Sentence.Realize L_dec (Language.Ultrapower.{u, u} D A) (structSharp R D)
        noMoreThanKSent := by
      have hstr : structSharp R D =
          (@FirstOrder.Language.Ultraproduct.structure I (fun _ ↦ A) D L_dec
            (fun _ ↦ structCirc R)) :=
        structSharp_eq_ultrapower_structCirc R D
      have hgen : ∀ (s : L_dec.Structure (Language.Ultrapower.{u, u} D A)),
          s = (@FirstOrder.Language.Ultraproduct.structure I (fun _ ↦ A) D L_dec
            (fun _ ↦ structCirc R)) →
          @Sentence.Realize L_dec (Language.Ultrapower.{u, u} D A) s noMoreThanKSent := by
        rintro s rfl
        exact (@Language.Ultrapower.sentence_realize_iff L_dec I A (structCirc R) D
          noMoreThanKSent).mpr hsent_A
      exact hgen (structSharp R D) hstr
    have hsent_N : @Sentence.Realize L_dec N sN noMoreThanKSent := (e.map_sentence _).mp hsent_M
    rw [Sentence.realize_not] at hsent_N
    change ¬ Formula.Realize (BoundedFormula.exs _) default at hsent_N
    rw [BoundedFormula.realize_exs] at hsent_N
    apply hsent_N
    let gN : Fin (k + 1) → N :=
      Fin.snoc (fun i : Fin k ↦ e (Language.Ultrapower.const D (enumSol i).1)) b
    refine ⟨gN, BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
      rcases p with ⟨p1, p2⟩
      split_ifs with hlt
      · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
        intro heq
        induction p1 using Fin.lastCases with
        | last =>
          induction p2 using Fin.lastCases with
          | last => exact lt_irrefl _ hlt
          | cast j =>
            simp only [gN, Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact hb ⟨Language.Ultrapower.const D (enumSol j).1, heq.symm⟩
        | cast i =>
          induction p2 using Fin.lastCases with
          | last =>
            simp only [gN, Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact hb ⟨Language.Ultrapower.const D (enumSol i).1, heq⟩
          | cast j =>
            simp only [gN, Fin.snoc_castSucc] at heq
            have hij := enumSol.injective (Subtype.ext
              (Language.Ultrapower.const_injective.{u, u} D (e.injective heq)))
            subst hij
            exact lt_irrefl _ hlt
      · exact BoundedFormula.realize_top.mpr trivial
    · refine BoundedFormula.realize_iInf.mpr fun i ↦ ?_
      rw [BoundedFormula.realize_relabel]
      induction i using Fin.lastCases with
      | last =>
        have hrel := hb_Ψ n
        dsimp only [Formula.Realize] at hrel
        refine Eq.mp ?_ hrel
        congr 1
        · ext j; fin_cases j; simp [gN, Fin.snoc_last]
        · ext (j : Fin 0); exact Fin.elim0 j
      | cast i' =>
        have hiA : @Formula.Realize L_dec A (structCirc R) (Fin 1) (Ψ n) ![(enumSol i').1] :=
          hfin.mem_toFinset.mp (enumSol i').2
        have hiM : @Formula.Realize L_dec (Language.Ultrapower.{u, u} D A) (structSharp R D)
            (Fin 1) (Ψ n) ![Language.Ultrapower.const D (enumSol i').1] := by
          have hstr : structSharp R D =
              (@FirstOrder.Language.Ultraproduct.structure I (fun _ ↦ A) D L_dec
            (fun _ ↦ structCirc R)) :=
            structSharp_eq_ultrapower_structCirc R D
          have hgen : ∀ (s : L_dec.Structure (Language.Ultrapower.{u, u} D A)),
              s = (@FirstOrder.Language.Ultraproduct.structure I (fun _ ↦ A) D L_dec
            (fun _ ↦ structCirc R)) →
              @Formula.Realize L_dec (Language.Ultrapower.{u, u} D A) s (Fin 1) (Ψ n)
                ![Language.Ultrapower.const D (enumSol i').1] := by
            rintro s rfl
            have hvec : (![Language.Ultrapower.const D (enumSol i').1] :
                Fin 1 → Language.Ultrapower.{u, u} D A) =
                Language.Ultrapower.const D ∘ ![(enumSol i').1] := by
              ext j; fin_cases j; rfl
            rw [hvec]
            exact (@Language.Ultrapower.formula_realize_const L_dec I A (structCirc R) D
              (Fin 1) (Ψ n) ![(enumSol i').1]).mpr hiA
          exact hgen (structSharp R D) hstr
        have hiN := (e.map_formula (Ψ n) ![Language.Ultrapower.const D (enumSol i').1]).mpr hiM
        have hvecN : (e ∘ (![Language.Ultrapower.const D (enumSol i').1] :
            Fin 1 → Language.Ultrapower.{u, u} D A)) =
            ![e (Language.Ultrapower.const D (enumSol i').1)] := by
          ext j; fin_cases j; rfl
        rw [hvecN] at hiN
        dsimp only [Formula.Realize] at hiN
        refine Eq.mp ?_ hiN
        congr 1
        · ext j; fin_cases j; simp [gN, Fin.snoc_castSucc]
        · ext (j : Fin 0); exact Fin.elim0 j
  let Pick (n : ℕ) := {g : Fin (n + 1) → A // Function.Injective g ∧
    ∀ k : Fin (n + 1), @Formula.Realize L_dec A (structCirc R) (Fin 1) (Ψ k.1) ![g k]}
  let hpick0 : Pick 0 :=
    let x₀ := Classical.choose (hSol_inf 0).nonempty
    let hx₀ := Classical.choose_spec (hSol_inf 0).nonempty
    ⟨![x₀],
     fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
     fun k ↦ by fin_cases k; exact hx₀⟩
  let hstep : ∀ n : ℕ, Pick n → Pick (n + 1) := fun n g ↦
    let hdiff_inf :
        ({m : A | @Formula.Realize L_dec A (structCirc R) (Fin 1) (Ψ (n + 1)) ![m]} \
          Set.range g.1).Infinite :=
      (hSol_inf (n + 1)).sdiff (Set.finite_range g.1)
    let y := Classical.choose hdiff_inf.nonempty
    let hy := Classical.choose_spec hdiff_inf.nonempty
    ⟨Fin.snoc g.1 y,
     by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hy.2 ⟨j', hij.symm⟩)
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hy.2 ⟨i', hij⟩)
        | cast j' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (g.2.1 hij),
     by
      intro k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy.1
      | cast k' => rw [Fin.snoc_castSucc]; exact g.2.2 k'⟩
  let pickSeq : (n : ℕ) → Pick n := Nat.rec hpick0 hstep
  have hpick_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin (m + 1)),
      (pickSeq n).1 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩ = (pickSeq m).1 k := by
    intro m n hmn
    induction hmn with
    | refl => intro k; rfl
    | @step r hr ih =>
      intro k
      let kr : Fin (r + 1) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hr)⟩
      have hstep_eq : (pickSeq (r + 1)).1 kr.castSucc = (pickSeq r).1 kr := by
        dsimp [pickSeq, hstep]
        exact Fin.snoc_castSucc _ _ kr
      exact hstep_eq.trans (ih k)
  let mOf : ℕ → A := fun n ↦ (pickSeq n).1 (Fin.last n)
  have hmOf_inj : Function.Injective mOf := by
    intro m n heq
    wlog hmn : m ≤ n generalizing m n
    · exact (this heq.symm (le_of_not_ge hmn)).symm
    have h1 := hpick_agree hmn (Fin.last m)
    have h2 : (pickSeq n).1 ⟨m, Nat.lt_of_lt_of_le (Fin.last m).2 (Nat.succ_le_succ hmn)⟩ =
        (pickSeq n).1 (Fin.last n) := h1.trans heq
    exact congrArg (Fin.val : Fin (n + 1) → ℕ) ((pickSeq n).2.1 h2)
  have hmOf_spec : ∀ (n k : ℕ), k ≤ n →
      @Formula.Realize L_dec A (structCirc R) (Fin 1) (φ k) ![mOf n] := by
    intro n k hkn
    have hΨ := (pickSeq n).2.2 (Fin.last n)
    dsimp only [Ψ, Formula.Realize] at hΨ
    exact BoundedFormula.realize_iInf.mp hΨ ⟨k, Nat.lt_succ_of_le hkn⟩
  obtain ⟨I', hI'_anti, hI'_mem, hI'_inter⟩ := hD
  have hI'_anti_le : ∀ {a b : ℕ}, a ≤ b → I' b ⊆ I' a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hI'_anti k).trans ih
  have hex_max : ∀ i : I, i ∈ I' 0 → ∃ n : ℕ, i ∈ I' n ∧ i ∉ I' (n + 1) := by
    intro i hi0
    by_contra hnot
    push Not at hnot
    have hi_inter : i ∈ ⋂ n : ℕ, I' n := Set.mem_iInter.mpr fun n ↦ Nat.rec hi0 hnot n
    rw [hI'_inter] at hi_inter
    exact hi_inter
  let a_seq : I → A := fun i ↦
    if h0 : i ∈ I' 0 then mOf (Classical.choose (hex_max i h0)) else Classical.arbitrary A
  refine ⟨(a_seq : Language.Ultrapower.{u, u} D A), ?_, ?_⟩
  · intro c heq
    have hconst_mem : {i : I | a_seq i = c} ∈ D := Quotient.exact' heq
    obtain ⟨i₀, hi₀_eq, hi₀_I⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hI'_mem 0))
    let m₀ := Classical.choose (hex_max i₀ hi₀_I)
    have hc_eq₀ : mOf m₀ = c := by
      have h0' : a_seq i₀ = c := hi₀_eq
      dsimp only [a_seq] at h0'
      rwa [dite_eq_left hi₀_I] at h0'
    obtain ⟨i₁, hi₁_eq, hi₁_I⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hI'_mem (m₀ + 1)))
    have hi₁_I0 : i₁ ∈ I' 0 := hI'_anti_le (Nat.zero_le (m₀ + 1)) hi₁_I
    have hc_eq₁ : mOf (Classical.choose (hex_max i₁ hi₁_I0)) = c := by
      have h1' : a_seq i₁ = c := hi₁_eq
      dsimp only [a_seq] at h1'
      rwa [dite_eq_left hi₁_I0] at h1'
    have hm_eq := hmOf_inj (hc_eq₁.trans hc_eq₀.symm)
    have hnot_mem := (Classical.choose_spec (hex_max i₁ hi₁_I0)).2
    rw [hm_eq] at hnot_mem
    exact hnot_mem hi₁_I
  · intro χ hχ
    have hχ_mem : χ ∈ q_b := hχ
    rw [hφ_surj] at hχ_mem
    obtain ⟨k, rfl⟩ := hχ_mem
    have hev : ∀ᶠ i : I in D, @Formula.Realize L_dec A (structCirc R) (Fin 1) (φ k) ![a_seq i] := by
      refine Filter.mem_of_superset (f := (D : Filter I)) (hI'_mem k) fun i hik ↦ ?_
      have hi0 : i ∈ I' 0 := hI'_anti_le (Nat.zero_le k) hik
      have hspec := Classical.choose_spec (hex_max i hi0)
      have hkne : k ≤ Classical.choose (hex_max i hi0) := by
        by_contra hlt
        push Not at hlt
        exact hspec.2 (hI'_anti_le hlt hik)
      have hai : a_seq i = mOf (Classical.choose (hex_max i hi0)) := dite_eq_left hi0
      change @Formula.Realize L_dec A (structCirc R) (Fin 1) (φ k) ![a_seq i]
      rw [hai]
      exact hmOf_spec _ k hkne
    have hgen : ∀ (s : L_dec.Structure (Language.Ultrapower.{u, u} D A)),
        s = (@FirstOrder.Language.Ultraproduct.structure I (fun _ ↦ A) D L_dec
            (fun _ ↦ structCirc R)) →
        @Formula.Realize L_dec (Language.Ultrapower.{u, u} D A) s (Fin 1) (φ k)
          ![(a_seq : Language.Ultrapower.{u, u} D A)] := by
      rintro s rfl
      have hvec : (![(a_seq : Language.Ultrapower.{u, u} D A)] :
          Fin 1 → (D : Filter I).Product (fun _ ↦ A)) =
          fun _ : Fin 1 ↦ ((a_seq : I → A) : (D : Filter I).Product (fun _ ↦ A)) := by
        ext j; fin_cases j; rfl
      rw [hvec]
      exact (Ultraproduct.realize_formula_cast (φ k) (fun _ : Fin 1 ↦ a_seq)).mpr
        (hev.mono fun i hi ↦ by
          have hveci : (fun _ : Fin 1 ↦ a_seq i) = ![a_seq i] := by ext j; fin_cases j; rfl
          rwa [hveci])
    exact hgen (structSharp R D) (structSharp_eq_ultrapower_structCirc R D)

end UltrapowerTypeHelpers

/-! ### Component Reachability and Elementary-Embedding Isomorphism Helpers -/

section DecomposedComponentHelpers

private lemma decomposedStructure_eq_mk {N : Type*} {IInf : Type u}
    (sN : (decomposedLang IInf).Structure N) :
    sN = mkDecomposedStructure
      {q | sN.RelMap (decomposedSRel IInf) ![q.1, q.2]}
      {q | sN.RelMap (decomposedPRel IInf) ![q.1, q.2]}
      (fun w ↦ sN.funMap (decomposedConst w) Fin.elim0) := by
  ext n fn x
  · cases n with
    | zero => congr 1; exact Subsingleton.elim _ _
    | succ _ => exact PEmpty.elim fn
  · match n, fn with
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | 2, DecomposedRel.S_rel =>
      change sN.RelMap (decomposedSRel IInf) x ↔
        (x 0, x 1) ∈ {q : N × N | sN.RelMap (decomposedSRel IInf) ![q.1, q.2]}
      rw [Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (sN.RelMap (decomposedSRel IInf)) ?_)
      ext j; fin_cases j <;> rfl
    | 2, DecomposedRel.P_rel =>
      change sN.RelMap (decomposedPRel IInf) x ↔
        (x 0, x 1) ∈ {q : N × N | sN.RelMap (decomposedPRel IInf) ![q.1, q.2]}
      rw [Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (sN.RelMap (decomposedPRel IInf)) ?_)
      ext j; fin_cases j <;> rfl
    | _ + 3, r => exact PEmpty.elim r

private lemma realize_decomposed_iff_mk {N : Type*} {IInf : Type u}
    (sN : (decomposedLang IInf).Structure N) {α : Type*}
    (φ : (decomposedLang IInf).Formula α) (v : α → N) :
    @Formula.Realize (decomposedLang IInf) N sN α φ v ↔
      @Formula.Realize (decomposedLang IInf) N
        (mkDecomposedStructure
          {q | sN.RelMap (decomposedSRel IInf) ![q.1, q.2]}
          {q | sN.RelMap (decomposedPRel IInf) ![q.1, q.2]}
          (fun w ↦ sN.funMap (decomposedConst w) Fin.elim0)) α φ v := by
  rw [← decomposedStructure_eq_mk sN]

private noncomputable def reachBallFormula {IInf : Type u} (n : ℕ) :
    (decomposedLang IInf).Formula (Fin 2) :=
  BoundedFormula.exs
    (BoundedFormula.equal (Term.var (Sum.inr ⟨0, Nat.zero_lt_succ n⟩))
        (Term.var (Sum.inl 0)) ⊓
      BoundedFormula.equal (Term.var (Sum.inr ⟨n, Nat.lt_succ_self n⟩))
        (Term.var (Sum.inl 1)) ⊓
      BoundedFormula.iInf fun k : Fin n ↦
        let z₀ : (decomposedLang IInf).Term (Fin 2 ⊕ Fin (n + 1)) :=
          Term.var (Sum.inr k.castSucc)
        let z₁ : (decomposedLang IInf).Term (Fin 2 ⊕ Fin (n + 1)) :=
          Term.var (Sum.inr k.succ)
        BoundedFormula.equal z₀ z₁ ⊔
          (Relations.boundedFormula₂ (decomposedSRel IInf) z₀ z₁ ⊔
           Relations.boundedFormula₂ (decomposedSRel IInf) z₁ z₀))

private lemma realize_reachBallFormula_iff {M : Type*} {IInf : Type u}
    (S P : SetRel M M) (d : IInf → M) (w v : M) (n : ℕ) :
    @Formula.Realize (decomposedLang IInf) M (mkDecomposedStructure S P d)
        (Fin 2) (reachBallFormula n) ![w, v] ↔ v ∈ reachBall S n w := by
  let _ : (decomposedLang IInf).Structure M := mkDecomposedStructure S P d
  induction n generalizing v with
  | zero =>
    rw [reachBall_zero, Set.mem_singleton_iff]
    simp only [reachBallFormula, BoundedFormula.realize_exs]
    constructor
    · rintro ⟨g, hg⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf] at hg
      obtain ⟨⟨h0, h1⟩, _⟩ := hg
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      exact h1.symm.trans h0
    · rintro rfl
      refine ⟨fun _ ↦ v, BoundedFormula.realize_inf.mpr
        ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · simp [BoundedFormula.Realize]
      · simp [BoundedFormula.Realize]
      · exact BoundedFormula.realize_iInf.mpr fun k ↦ Fin.elim0 k
  | succ n ih =>
    rw [reachBall_succ]
    simp only [reachBallFormula, BoundedFormula.realize_exs]
    constructor
    · rintro ⟨g, hg⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf] at hg
      obtain ⟨⟨h0, h1⟩, hsteps⟩ := hg
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      have hz_mem : g ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ ∈ reachBall S n w := by
        refine (ih (g ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)).mp ?_
        simp only [reachBallFormula, BoundedFormula.realize_exs]
        refine ⟨Fin.init g, BoundedFormula.realize_inf.mpr
          ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
        · exact h0
        · simp [BoundedFormula.Realize, Fin.init]
        · refine BoundedFormula.realize_iInf.mpr fun k ↦ ?_
          have hk := BoundedFormula.realize_iInf.mp hsteps k.castSucc
          simpa [BoundedFormula.Realize, Relations.boundedFormula₂, mkDecomposedStructure_S,
            Fin.init] using hk
      have hlast := BoundedFormula.realize_iInf.mp hsteps (Fin.last n)
      simp only [BoundedFormula.realize_sup, BoundedFormula.Realize, Term.realize_var,
        Sum.elim_inr, Relations.boundedFormula₂] at hlast
      change g ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ =
          g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∨
        (g ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩,
          g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) ∈ S ∨
        (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩,
          g ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) ∈ S at hlast
      rw [h1] at hlast
      rcases hlast with heq | hrel | hrel
      · rw [← heq]
        exact reachBall_mono (Nat.le_succ n) w hz_mem
      · exact Or.inr ⟨_, hz_mem, Or.inl hrel⟩
      · exact Or.inr ⟨_, hz_mem, Or.inr hrel⟩
    · intro hv
      have hex_step : ∃ z ∈ reachBall S n w, z = v ∨ (z, v) ∈ S ∨ (v, z) ∈ S := by
        rcases hv with hv_n | ⟨z, hz_n, hzv⟩
        · exact ⟨v, hv_n, Or.inl rfl⟩
        · exact ⟨z, hz_n, Or.inr hzv⟩
      obtain ⟨z, hz_n, hstep_z⟩ := hex_step
      have hg := (ih z).mpr hz_n
      simp only [reachBallFormula, BoundedFormula.realize_exs] at hg
      obtain ⟨g₀, hg₀⟩ := hg
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf] at hg₀
      obtain ⟨⟨h0, h1⟩, hsteps⟩ := hg₀
      refine ⟨Fin.snoc g₀ v, BoundedFormula.realize_inf.mpr
        ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · simpa [BoundedFormula.Realize, Fin.snoc_castSucc] using h0
      · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact Fin.snoc_last (α := fun _ ↦ M) v g₀
      · refine BoundedFormula.realize_iInf.mpr fun k ↦ ?_
        induction k using Fin.lastCases with
        | last =>
          have h1' : g₀ (Fin.last n) = z := h1
          have hstep' : g₀ (Fin.last n) = v ∨
              (g₀ (Fin.last n), v) ∈ S ∨ (v, g₀ (Fin.last n)) ∈ S := by
            simpa [h1'] using hstep_z
          simpa [BoundedFormula.realize_sup, BoundedFormula.Realize, Term.realize_var,
            Sum.elim_inr, Relations.boundedFormula₂, mkDecomposedStructure_S,
            Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hstep'
        | cast k' =>
          have hk' := BoundedFormula.realize_iInf.mp hsteps k'
          simp only [BoundedFormula.realize_sup, BoundedFormula.realize_rel,
            BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
            Relations.boundedFormula₂, mkDecomposedStructure_S,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk' ⊢
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hk'

private def sRelOf {M : Type*} {IInf : Type u} (s : (decomposedLang IInf).Structure M) :
    SetRel M M :=
  {q | s.RelMap (decomposedSRel IInf) ![q.1, q.2]}

private def pRelOf {M : Type*} {IInf : Type u} (s : (decomposedLang IInf).Structure M) :
    SetRel M M :=
  {q | s.RelMap (decomposedPRel IInf) ![q.1, q.2]}

private def constOf {M : Type*} {IInf : Type u} (s : (decomposedLang IInf).Structure M)
    (t : IInf) : M :=
  s.funMap (decomposedConst t) Fin.elim0

private lemma pointedPOmegaIso_elementary_eval {M₁ M₂ : Type*} {IInf : Type u} [Finite IInf]
    {S₁ P₁ : SetRel M₁ M₁} {d₁ : IInf → M₁}
    (s₂ : (decomposedLang IInf).Structure M₂)
    {d : ℕ} (hS₁ : IsBoundedWith S₁ d)
    (hd₁_iso : ∀ (t : IInf) (y : M₁), (d₁ t, y) ∉ S₁ ∧ (y, d₁ t) ∉ S₁)
    (hd₂_iso : ∀ (t : IInf) (y : M₂),
      (constOf s₂ t, y) ∉ sRelOf s₂ ∧ (y, constOf s₂ t) ∉ sRelOf s₂)
    (e : @Language.ElementaryEmbedding (decomposedLang IInf) M₁ M₂
      (mkDecomposedStructure S₁ P₁ d₁) s₂)
    (u : M₁) (hu : ∀ t : IInf, u ≠ d₁ t) :
    Nonempty (PointedPOmegaIso S₁ P₁ d₁ (sRelOf s₂) (pRelOf s₂) (constOf s₂) u (e u)) := by
  let _ : (decomposedLang IInf).Structure M₁ := mkDecomposedStructure S₁ P₁ d₁
  let _ : (decomposedLang IInf).Structure M₂ := s₂
  refine nonempty_pointedPOmegaIso_of_forall_ball (hS₁.finite_reachBall · u) fun n ↦ ?_
  have hfin := hS₁.finite_reachBall n u
  have hreal₁ : @Formula.Realize (decomposedLang IInf) M₁ (mkDecomposedStructure S₁ P₁ d₁) (Fin 1)
      (generalBallFormula S₁ P₁ d₁ u n hfin) ![u] :=
    (realize_generalBallFormula_iff S₁ P₁ d₁ u n hfin S₁ P₁ d₁ hd₁_iso u hu).mpr
      ⟨PointedPBallIso.refl S₁ P₁ d₁ n u⟩
  have hreal₂ := (e.map_formula (generalBallFormula S₁ P₁ d₁ u n hfin) ![u]).mpr hreal₁
  have hvec : (e ∘ (![u] : Fin 1 → M₁)) = ![e u] := by ext j; fin_cases j; rfl
  rw [hvec] at hreal₂
  have hreal₂' :=
    (realize_decomposed_iff_mk s₂ (generalBallFormula S₁ P₁ d₁ u n hfin) ![e u]).mp hreal₂
  have heu : ∀ t : IInf, e u ≠ constOf s₂ t := by
    intro t heq
    have hdt : e (d₁ t) = constOf s₂ t :=
      (e.map_fun (decomposedConst t) Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))
    exact hu t (e.injective (heq.trans hdt.symm))
  exact (realize_generalBallFormula_iff S₁ P₁ d₁ u n hfin (sRelOf s₂) (pRelOf s₂) (constOf s₂)
    hd₂_iso (e u) heu).mp hreal₂'

private lemma pointedPOmegaIso_of_elementaryEmbedding_right {M₁ M₂ : Type*} {IInf : Type u}
    [Finite IInf] {S₁ P₁ : SetRel M₁ M₁} {d₁ : IInf → M₁}
    (s₂ : (decomposedLang IInf).Structure M₂)
    {d : ℕ} (hS₁ : IsBoundedWith S₁ d)
    (hd₁_iso : ∀ (t : IInf) (y : M₁), (d₁ t, y) ∉ S₁ ∧ (y, d₁ t) ∉ S₁)
    (hd₂_iso : ∀ (t : IInf) (y : M₂),
      (constOf s₂ t, y) ∉ sRelOf s₂ ∧ (y, constOf s₂ t) ∉ sRelOf s₂)
    {b₀ : M₁} (hb₀ : ∀ t : IInf, b₀ ≠ d₁ t)
    {b : M₂} (hb : ∀ t : IInf, b ≠ constOf s₂ t)
    (htp : ∀ χ : (decomposedLang IInf).Formula (Fin 1),
      @Formula.Realize (decomposedLang IInf) M₂ s₂ (Fin 1) χ ![b] →
        @Formula.Realize (decomposedLang IInf) M₁ (mkDecomposedStructure S₁ P₁ d₁)
          (Fin 1) χ ![b₀]) :
    Nonempty (PointedPOmegaIso S₁ P₁ d₁ (sRelOf s₂) (pRelOf s₂) (constOf s₂) b₀ b) := by
  let _ : (decomposedLang IInf).Structure M₁ := mkDecomposedStructure S₁ P₁ d₁
  let _ : (decomposedLang IInf).Structure M₂ := s₂
  refine nonempty_pointedPOmegaIso_of_forall_ball (hS₁.finite_reachBall · b₀) fun n ↦ ?_
  have hfin := hS₁.finite_reachBall n b₀
  have hreal₁ : @Formula.Realize (decomposedLang IInf) M₁ (mkDecomposedStructure S₁ P₁ d₁) (Fin 1)
      (generalBallFormula S₁ P₁ d₁ b₀ n hfin) ![b₀] :=
    (realize_generalBallFormula_iff S₁ P₁ d₁ b₀ n hfin S₁ P₁ d₁ hd₁_iso b₀ hb₀).mpr
      ⟨PointedPBallIso.refl S₁ P₁ d₁ n b₀⟩
  have hreal₂ : @Formula.Realize (decomposedLang IInf) M₂ s₂ (Fin 1)
      (generalBallFormula S₁ P₁ d₁ b₀ n hfin) ![b] := by
    by_contra hnot
    exact htp (∼(generalBallFormula S₁ P₁ d₁ b₀ n hfin)) hnot hreal₁
  have hreal₂' :=
    (realize_decomposed_iff_mk s₂ (generalBallFormula S₁ P₁ d₁ b₀ n hfin) ![b]).mp hreal₂
  exact (realize_generalBallFormula_iff S₁ P₁ d₁ b₀ n hfin (sRelOf s₂) (pRelOf s₂) (constOf s₂)
    hd₂_iso b hb).mp hreal₂'

private lemma notMem_reachOmega_elementary_of_disjoint {M₁ M₂ : Type*} {IInf : Type u}
    {S₁ P₁ : SetRel M₁ M₁} {d₁ : IInf → M₁} (s₂ : (decomposedLang IInf).Structure M₂)
    (e : @Language.ElementaryEmbedding (decomposedLang IInf) M₁ M₂
      (mkDecomposedStructure S₁ P₁ d₁) s₂)
    {x y : M₁} (hne : reachOmega S₁ x ≠ reachOmega S₁ y) :
    e y ∉ reachOmega (sRelOf s₂) (e x) := by
  let _ : (decomposedLang IInf).Structure M₁ := mkDecomposedStructure S₁ P₁ d₁
  let _ : (decomposedLang IInf).Structure M₂ := s₂
  intro hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  have hreal₂ : @Formula.Realize (decomposedLang IInf) M₂ s₂ (Fin 2) (reachBallFormula n)
      ![e x, e y] :=
    (realize_decomposed_iff_mk s₂ (reachBallFormula n) ![e x, e y]).mpr
      ((realize_reachBallFormula_iff (sRelOf s₂) (pRelOf s₂) (constOf s₂) (e x) (e y) n).mpr hn)
  have hvec : (e ∘ (![x, y] : Fin 2 → M₁)) = ![e x, e y] := by
    ext j; fin_cases j <;> rfl
  rw [← hvec] at hreal₂
  have hreal₁ := (e.map_formula (reachBallFormula n) ![x, y]).mp hreal₂
  have hy_ball : y ∈ reachBall S₁ n x :=
    (realize_reachBallFormula_iff S₁ P₁ d₁ x y n).mp hreal₁
  exact hne (reachOmega_eq_of_mem S₁ (Set.mem_iUnion.mpr ⟨n, hy_ball⟩)).symm

private lemma notMem_reachOmega_of_notMem_range {M₁ M₂ : Type*} {IInf : Type u}
    {S₁ P₁ : SetRel M₁ M₁} {d₁ : IInf → M₁} (s₂ : (decomposedLang IInf).Structure M₂)
    {d : ℕ} (hS₁ : IsBoundedWith S₁ d)
    (e : @Language.ElementaryEmbedding (decomposedLang IInf) M₁ M₂
      (mkDecomposedStructure S₁ P₁ d₁) s₂)
    (x : M₁) {b : M₂} (hb : b ∉ Set.range e) :
    e x ∉ reachOmega (sRelOf s₂) b := by
  classical
  let _ : (decomposedLang IInf).Structure M₁ := mkDecomposedStructure S₁ P₁ d₁
  let _ : (decomposedLang IInf).Structure M₂ := s₂
  intro hmem
  have hb_mem : b ∈ reachOmega (sRelOf s₂) (e x) := by
    rw [reachOmega_eq_of_mem (sRelOf s₂) hmem]
    exact mem_reachOmega_self (sRelOf s₂) b
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb_mem
  have hfin := hS₁.finite_reachBall n x
  let F : Finset M₁ := hfin.toFinset
  let k : ℕ := F.card
  let enumF : Fin k ≃ F := F.equivFin.symm
  let L_dec := decomposedLang IInf
  let ballClosed : L_dec.Formula (Fin (k + 1)) :=
    BoundedFormula.all
      (BoundedFormula.relabel
        (fun i : Fin 2 ↦ if i = 0 then Sum.inl (Fin.last k) else Sum.inr (0 : Fin 1))
        (reachBallFormula n : L_dec.BoundedFormula (Fin 2) 0) ⟹
       BoundedFormula.iSup fun j : Fin k ↦
        BoundedFormula.equal (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inl j.castSucc)))
  let v₁ : Fin (k + 1) → M₁ := Fin.snoc (fun j : Fin k ↦ (enumF j).1) x
  have hreal₁ : @Formula.Realize L_dec M₁ (mkDecomposedStructure S₁ P₁ d₁)
      (Fin (k + 1)) ballClosed v₁ := by
    simp only [ballClosed, Formula.Realize, BoundedFormula.realize_all]
    intro z hz
    rw [BoundedFormula.realize_relabel] at hz
    have hz_ball : z ∈ reachBall S₁ n x := by
      refine (realize_reachBallFormula_iff S₁ P₁ d₁ x z n).mp ?_
      refine Eq.mp ?_ hz
      congr 1
      · funext i
        fin_cases i
        · dsimp only [v₁]; simp [Fin.snoc_last]
        · rfl
      · exact Subsingleton.elim _ _
    have hzF : z ∈ F := hfin.mem_toFinset.mpr hz_ball
    rw [BoundedFormula.realize_iSup]
    refine ⟨enumF.symm ⟨z, hzF⟩, ?_⟩
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    change z = v₁ (enumF.symm ⟨z, hzF⟩).castSucc
    simp [v₁, Fin.snoc_castSucc]
  have hreal₂ := (e.map_formula ballClosed v₁).mpr hreal₁
  simp only [ballClosed, Formula.Realize, BoundedFormula.realize_all] at hreal₂
  have hball_b : @Formula.Realize L_dec M₂ s₂ (Fin 2) (reachBallFormula n) ![e x, b] :=
    (realize_decomposed_iff_mk s₂ (reachBallFormula n) ![e x, b]).mpr
      ((realize_reachBallFormula_iff (sRelOf s₂) (pRelOf s₂) (constOf s₂) (e x) b n).mpr hn)
  have hb_in : @BoundedFormula.Realize L_dec M₂ s₂ (Fin (k + 1)) 1
      (BoundedFormula.iSup fun j : Fin k ↦
        BoundedFormula.equal (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inl j.castSucc)))
      (e ∘ v₁) (Fin.snoc default b) := by
    refine hreal₂ b ?_
    rw [BoundedFormula.realize_relabel]
    dsimp only [Formula.Realize] at hball_b
    refine Eq.mp ?_ hball_b
    congr 1
    · funext i
      fin_cases i
      · dsimp only [v₁]; simp [Fin.snoc_last]
      · rfl
    · exact Subsingleton.elim _ _
  rw [BoundedFormula.realize_iSup] at hb_in
  obtain ⟨j, hj⟩ := hb_in
  simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hj
  change b = (⇑e ∘ v₁) j.castSucc at hj
  have hj' : e (enumF j).1 = b := by
    simpa [v₁, Fin.snoc_castSucc] using hj.symm
  exact hb ⟨(enumF j).1, hj'⟩

end DecomposedComponentHelpers

/-! ### Saturation of Regular Ultrapowers (Theorem 2.14) -/

section RegularUltrapowerSaturation

private lemma realize_decomposedConst_zero {N : Type*} {IInf : Type u}
    (sN : (decomposedLang IInf).Structure N) {α : Type*} (v : α → N) (t : IInf) :
    @Term.realize (decomposedLang IInf) N sN α v
      (Term.func (l := 0) (decomposedConst t) Fin.elim0) =
    sN.funMap (decomposedConst t) Fin.elim0 := by
  rw [@Term.realize_func (decomposedLang IInf) N sN]
  exact congrArg (sN.funMap (decomposedConst t)) (Subsingleton.elim _ Fin.elim0)

private lemma realize_boundedFormula₂_rel {N : Type*} {IInf : Type u}
    (sN : (decomposedLang IInf).Structure N) {α : Type*} (v : α → N)
    (r : (decomposedLang IInf).Relations 2)
    (t₁ t₂ : (decomposedLang IInf).Term (α ⊕ Fin 0)) :
    @BoundedFormula.Realize (decomposedLang IInf) N sN α 0
      (Relations.boundedFormula₂ r t₁ t₂) v Fin.elim0 ↔
    sN.RelMap r ![Term.realize (Sum.elim v Fin.elim0) t₁,
      Term.realize (Sum.elim v Fin.elim0) t₂] := by
  dsimp only [Relations.boundedFormula₂]
  rw [BoundedFormula.realize_rel]
  refine iff_of_eq (congrArg (sN.RelMap r) ?_)
  ext j; fin_cases j <;> rfl

private lemma isLambdaSaturated_structSharp {A I : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hD : IsRegularUltrafilter D κ) :
    @Language.IsLambdaSaturated (decomposedLang (infDegreeNodes R))
      (Language.Ultrapower.{u, u} D A) (structSharp R D) ((2 : Cardinal.{u}) ^ κ) := by
  classical
  let L_dec : Language.{u, 0} := decomposedLang (infDegreeNodes R)
  let _ : L_dec.Structure (Language.Ultrapower.{u, u} D A) := structSharp R D
  by_cases hEmpty : IsEmpty A
  · have hEmptyU : IsEmpty (Language.Ultrapower.{u, u} D A) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨f, _⟩ := Quotient.exists_rep x
      obtain ⟨i₀, _⟩ := Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ D)
      exact hEmpty.false (f i₀)
    have _ : Subsingleton (Language.Ultrapower.{u, u} D A) := ⟨fun x ↦ hEmptyU.elim x⟩
    exact @FirstOrder.Language.IsLambdaSaturated.of_finite L_dec
      (Language.Ultrapower.{u, u} D A) (structSharp R D) _ ((2 : Cardinal.{u}) ^ κ)
  have _ : Nonempty A := not_isEmpty_iff.mp hEmpty
  rw [FirstOrder.Language.isLambdaSaturated_iff_forall_directed_one_type]
  intro J hJ a p_sharp hp_top hp_inf hp_sat
  let lamN : Cardinal.{u} := Order.succ (max ℵ₀ #J)
  have hJ_lt : #J < lamN := lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  obtain ⟨N, sN, e, hN_sat⟩ :=
    FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated
      L_dec (Language.Ultrapower.{u, u} D A) lamN
  let _ : L_dec.Structure N := sN
  have hp_sat_N : ∀ φ ∈ p_sharp,
      ∃ x : N, @Formula.Realize L_dec N sN (J ⊕ Unit) φ (Sum.elim (e ∘ a) fun _ ↦ x) := by
    intro φ hφ
    obtain ⟨x, hx⟩ := hp_sat φ hφ
    refine ⟨e x, ?_⟩
    have hvec : (e ∘ (Sum.elim a fun _ : Unit ↦ x)) = Sum.elim (e ∘ a) fun _ : Unit ↦ e x := by
      ext z; cases z <;> rfl
    rw [← hvec]
    exact (e.map_formula φ (Sum.elim a fun _ ↦ x)).mpr hx
  obtain ⟨b, hb_real⟩ :=
    hN_sat.exists_realize_of_directed_one_type hJ_lt (e ∘ a) p_sharp hp_top hp_inf hp_sat_N
  by_cases hb_range : b ∈ Set.range e
  · obtain ⟨c, rfl⟩ := hb_range
    refine ⟨c, fun φ hφ ↦ ?_⟩
    have h1 := hb_real φ hφ
    have hvec : (e ∘ (Sum.elim a fun _ : Unit ↦ c)) = Sum.elim (e ∘ a) fun _ : Unit ↦ e c := by
      ext z; cases z <;> rfl
    rw [← hvec] at h1
    exact (e.map_formula φ (Sum.elim a fun _ ↦ c)).mp h1
  · obtain ⟨b₀, hb₀_nondiag, hb₀_tp⟩ :=
      exists_nondiag_realize_of_notMem_range (hD.isAlephOneIncomplete hκ) sN e hb_range
    let IInf := infDegreeNodes R
    let S_star := ultrapowerRel (boundedPart R) D
    let P_star := ultrapowerRel (infEdges R) D
    let d_star : IInf → Language.Ultrapower.{u, u} D A :=
      fun t ↦ Language.Ultrapower.const D t.1
    let S_N : SetRel N N := {q | sN.RelMap (decomposedSRel IInf) ![q.1, q.2]}
    let P_N : SetRel N N := {q | sN.RelMap (decomposedPRel IInf) ![q.1, q.2]}
    let d_N : IInf → N := fun t ↦ sN.funMap (decomposedConst t) Fin.elim0
    have hS_star_bdd : IsBoundedWith S_star d :=
      (isBoundedWith_boundedPart hR).ultrapowerRel_isBoundedWith D
    have hd_N_iso : ∀ (t : IInf) (y : N), (d_N t, y) ∉ S_N ∧ (y, d_N t) ∉ S_N := by
      intro t y
      let isoSent : L_dec.Sentence :=
        BoundedFormula.all
          (∼(Relations.boundedFormula₂ (decomposedSRel IInf)
            (Term.func (l := 0) (decomposedConst t) Fin.elim0) (Term.var (Sum.inr 0))) ⊓
           ∼(Relations.boundedFormula₂ (decomposedSRel IInf)
            (Term.var (Sum.inr 0)) (Term.func (l := 0) (decomposedConst t) Fin.elim0)))
      have hsent_star : @Sentence.Realize L_dec (Language.Ultrapower.{u, u} D A)
          (structSharp R D) isoSent := by
        dsimp only [isoSent, Sentence.Realize, Formula.Realize]
        intro z
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_not]
        simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel,
          Term.realize_func, Term.realize_var, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mkDecomposedStructure_S]
        exact structSharp_hd_iso R D t z
      have hsent_N := (e.map_sentence isoSent).mp hsent_star
      dsimp only [isoSent, Sentence.Realize, Formula.Realize] at hsent_N
      have hy := hsent_N y
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_not] at hy
      refine ⟨fun h1 ↦ hy.1 ?_, fun h2 ↦ hy.2 ?_⟩
      · simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel]
        refine Eq.mp (congrArg (sN.RelMap (decomposedSRel IInf)) ?_) h1
        ext j; fin_cases j
        · simp [d_N, Subsingleton.elim _ (Fin.elim0 (α := N))]
        · rfl
      · simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel]
        refine Eq.mp (congrArg (sN.RelMap (decomposedSRel IInf)) ?_) h2
        ext j; fin_cases j
        · rfl
        · simp [d_N, Subsingleton.elim _ (Fin.elim0 (α := N))]
    have hP_N_end : ∀ u v : N, (u, v) ∈ P_N → (∃ t : IInf, u = d_N t) ∨
        (∃ t : IInf, v = d_N t) := by
      let endSent : L_dec.Sentence :=
        BoundedFormula.all (BoundedFormula.all
          (Relations.boundedFormula₂ (decomposedPRel IInf)
            (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⟹
           (BoundedFormula.iSup fun t : IInf ↦
              BoundedFormula.equal (Term.var (Sum.inr 0))
                (Term.func (l := 0) (decomposedConst t) Fin.elim0)) ⊔
           (BoundedFormula.iSup fun t : IInf ↦
              BoundedFormula.equal (Term.var (Sum.inr 1))
                (Term.func (l := 0) (decomposedConst t) Fin.elim0))))
      have hsent_star : @Sentence.Realize L_dec (Language.Ultrapower.{u, u} D A)
          (structSharp R D) endSent := by
        dsimp only [endSent, Sentence.Realize, Formula.Realize]
        intro u v huv
        have huv' : (u, v) ∈ P_star := by
          simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel,
            mkDecomposedStructure_P] at huv
          exact huv
        rcases structSharp_P_endpoints D u v huv' with ⟨t, ht⟩ | ⟨t, ht⟩
        · refine BoundedFormula.realize_sup.mpr (Or.inl (BoundedFormula.realize_iSup.mpr ⟨t, ?_⟩))
          simp only [BoundedFormula.Realize, Term.realize_var, Term.realize_func,
            Sum.elim_inr, Fin.snoc_zero]
          exact ht
        · refine BoundedFormula.realize_sup.mpr (Or.inr (BoundedFormula.realize_iSup.mpr ⟨t, ?_⟩))
          simp only [BoundedFormula.Realize, Term.realize_var, Term.realize_func,
            Sum.elim_inr]
          exact ht
      have hsent_N := (e.map_sentence endSent).mp hsent_star
      intro u v huv
      dsimp only [endSent, Sentence.Realize, Formula.Realize] at hsent_N
      have h3 := hsent_N u v (by
        simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel]
        refine Eq.mp (congrArg (sN.RelMap (decomposedPRel IInf)) ?_) huv
        ext j; fin_cases j <;> rfl)
      rcases BoundedFormula.realize_sup.mp h3 with hL | hR'
      · obtain ⟨t, ht⟩ := BoundedFormula.realize_iSup.mp hL
        simp only [BoundedFormula.Realize, Term.realize_var, Term.realize_func,
          Sum.elim_inr, Fin.snoc_zero] at ht
        exact Or.inl ⟨t, ht.trans (congrArg _ (Subsingleton.elim _ _))⟩
      · obtain ⟨t, ht⟩ := BoundedFormula.realize_iSup.mp hR'
        simp only [BoundedFormula.Realize, Term.realize_var, Term.realize_func,
          Sum.elim_inr] at ht
        exact Or.inr ⟨t, ht.trans (congrArg _ (Subsingleton.elim _ _))⟩
    have hb_ne_dN : ∀ t : IInf, b ≠ d_N t := fun t heq ↦ hb_range ⟨d_star t,
      ((e.map_fun (decomposedConst t) Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))).trans
        heq.symm⟩
    obtain ⟨η_b₀_b⟩ :=
      pointedPOmegaIso_of_elementaryEmbedding_right sN hS_star_bdd (structSharp_hd_iso R D) hd_N_iso
        (fun t ↦ hb₀_nondiag t.1) hb_ne_dN hb₀_tp
    let CompSet := {S : Set (Language.Ultrapower.{u, u} D A) |
      ∃ y : Language.Ultrapower.{u, u} D A, (∀ c : A, y ≠ Language.Ultrapower.const D c) ∧
        Nonempty (PointedPOmegaIso S_star P_star d_star S_star P_star d_star y b₀) ∧
        reachOmega S_star y = S}
    have hComp_card : (2 : Cardinal.{u}) ^ κ ≤ Cardinal.lift.{u, u} #CompSet :=
      lemma_26_iii hR hκ hD b₀ hb₀_nondiag
    have hdiff_nonempty : (CompSet \ Set.range fun j : J ↦ reachOmega S_star (a j)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hBad_lt : Cardinal.lift.{u, u} #(Set.range fun j : J ↦ reachOmega S_star (a j)) <
          (2 : Cardinal.{u}) ^ κ := by
        rw [Cardinal.lift_id]; exact lt_of_le_of_lt Cardinal.mk_range_le hJ
      exact not_lt_of_ge (hComp_card.trans (Cardinal.lift_le.{u, u}.mpr
        (Cardinal.mk_le_of_injective (Set.inclusion_injective hempty)))) hBad_lt
    obtain ⟨S₀, ⟨y₀, hy₀_nondiag, ⟨η_y₀_b₀⟩, hy₀_S⟩, hS₀_notBad⟩ := hdiff_nonempty
    have hy₀_avoid : ∀ j : J, reachOmega S_star y₀ ≠ reachOmega S_star (a j) :=
      fun j heq ↦ hS₀_notBad ⟨j, heq.symm.trans hy₀_S⟩
    obtain ⟨η_ey₀_y₀⟩ :=
      pointedPOmegaIso_elementary_eval sN hS_star_bdd (structSharp_hd_iso R D) hd_N_iso e
        y₀ (fun t ↦ hy₀_nondiag t.1)
    let η : PointedPOmegaIso S_N P_N d_N S_N P_N d_N (e y₀) b :=
      (η_ey₀_y₀.symm.trans η_y₀_b₀).trans η_b₀_b
    have hey₀_ne_dN : ∀ t : IInf, e y₀ ≠ d_N t := fun t heq ↦
      hy₀_nondiag t.1 (e.injective (heq.trans
        ((e.map_fun (decomposedConst t) Fin.elim0).trans
          (congrArg _ (Subsingleton.elim _ _))).symm))
    have hne_comp : reachOmega S_N (e y₀) ≠ reachOmega S_N b := fun heq ↦
      notMem_reachOmega_of_notMem_range sN hS_star_bdd e y₀ hb_range
        (heq ▸ mem_reachOmega_self S_N (e y₀))
    let σ := swapOmegaComponentEquiv hd_N_iso hP_N_end hey₀_ne_dN hb_ne_dN hne_comp η
    have hσ_ey₀ : σ (e y₀) = b := by
      change (if h1 : e y₀ ∈ reachOmega S_N (e y₀) then
        (η.toOmegaIso ⟨e y₀, h1⟩ : N) else _) = b
      rw [dite_eq_left (mem_reachOmega_self S_N (e y₀))]
      exact congrArg Subtype.val η.apply_root
    have hσ_ai : ∀ j : J, σ (e (a j)) = e (a j) := by
      intro j
      have hnot₁ : e (a j) ∉ reachOmega S_N (e y₀) :=
        notMem_reachOmega_elementary_of_disjoint sN e (hy₀_avoid j)
      have hnot₂ : e (a j) ∉ reachOmega S_N b :=
        notMem_reachOmega_of_notMem_range sN hS_star_bdd e (a j) hb_range
      change (if h1 : e (a j) ∈ reachOmega S_N (e y₀) then _ else
        if h2 : e (a j) ∈ reachOmega S_N b then _ else e (a j)) = e (a j)
      rw [dite_eq_right hnot₁, dite_eq_right hnot₂]
    refine ⟨y₀, fun φ hφ ↦ ?_⟩
    have h1 := hb_real φ hφ
    have hvecσ : (σ ∘ (Sum.elim (e ∘ a) fun _ : Unit ↦ e y₀)) =
        Sum.elim (e ∘ a) fun _ : Unit ↦ b := by
      ext (j | _) <;> [exact hσ_ai j; exact hσ_ey₀]
    rw [← hvecσ] at h1
    have h2' := (@FirstOrder.Language.ElementaryEmbedding.map_formula L_dec N N
      (mkDecomposedStructure S_N P_N d_N) (mkDecomposedStructure S_N P_N d_N)
      (@FirstOrder.Language.Equiv.toElementaryEmbedding L_dec N N
        (mkDecomposedStructure S_N P_N d_N) (mkDecomposedStructure S_N P_N d_N) σ)
      (J ⊕ Unit) φ (Sum.elim (e ∘ a) fun _ ↦ e y₀)).mp
      ((realize_decomposed_iff_mk sN φ _).mp h1)
    have h2 := (realize_decomposed_iff_mk sN φ (Sum.elim (e ∘ a) fun _ ↦ e y₀)).mpr h2'
    have h2_inst : Formula.Realize φ (⇑e ∘ Sum.elim a fun _ ↦ y₀) := by
      convert h2 using 2; ext z; cases z <;> rfl
    exact (e.map_formula φ (Sum.elim a fun _ ↦ y₀)).mp h2_inst

/-- Theorem 2.14 (`sat`), ultrapower case: for any almost bounded relation `R` on `A` and any
`κ`-regular ultrafilter `D` with `ℵ₀ ≤ κ`, the ultrapower $\mathcal{A}^* = \mathcal{A}^I / D$ is
$2^\kappa$-saturated. -/
theorem thm_sat_ultrapower {A I : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hD : IsRegularUltrafilter D κ) :
    @Language.IsLambdaSaturated Language.graph (Language.Ultrapower.{u, u} D A)
      (ultrapowerRel R D).toGraphStructure ((2 : Cardinal.{u}) ^ κ) := by
  classical
  let _ : Language.graph.Structure (Language.Ultrapower.{u, u} D A) :=
    (ultrapowerRel R D).toGraphStructure
  rw [FirstOrder.Language.isLambdaSaturated_iff_forall_directed_one_type]
  intro J hJ a p h_top h_inf h_sat
  let L_dec : Language.{u, 0} := decomposedLang (infDegreeNodes R)
  let _ : L_dec.Structure (Language.Ultrapower.{u, u} D A) := structSharp R D
  let p_sharp : Set (L_dec.Formula (J ⊕ Unit)) :=
    toDecomposedFormula (infDegreeNodes R) '' p
  have hp_top : ⊤ ∈ p_sharp := ⟨⊤, h_top, toDecomposedFormula_top _⟩
  have hp_inf : ∀ φ ∈ p_sharp, ∀ ψ ∈ p_sharp, φ ⊓ ψ ∈ p_sharp := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    exact ⟨φ ⊓ ψ, h_inf φ hφ ψ hψ, toDecomposedFormula_inf _ φ ψ⟩
  have hp_sat : ∀ φ ∈ p_sharp,
      ∃ x, @Formula.Realize L_dec (Language.Ultrapower.{u, u} D A) (structSharp R D)
        (J ⊕ Unit) φ (Sum.elim a fun _ ↦ x) := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨x, hx⟩ := h_sat φ hφ
    exact ⟨x, (realize_toDecomposedFormula_sharp R D φ (Sum.elim a fun _ ↦ x)).mpr hx⟩
  obtain ⟨b, hb⟩ :=
    (isLambdaSaturated_structSharp hR D hκ hD).exists_realize_of_directed_one_type
      hJ a p_sharp hp_top hp_inf hp_sat
  exact ⟨b, fun φ hφ ↦
    (realize_toDecomposedFormula_sharp R D φ (Sum.elim a fun _ ↦ b)).mp
      (hb (toDecomposedFormula (infDegreeNodes R) φ) ⟨φ, hφ, rfl⟩)⟩

/-- Theorem 2.14 (`sat`), ultrafilter extension case: for any almost bounded relation `R` on `A`,
its ultrafilter extension $\mathcal{A}^{\mathrm{ue}} = \langle \beta A, R^{\mathrm{ue}} \rangle$
is $2^{2^{\aleph_0}}$-saturated. -/
theorem thm_sat_ue {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] :
    @Language.IsLambdaSaturated Language.graph (Ultrafilter A)
      R.ultrafilterExtension.toGraphStructure
      ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀)) := by
  classical
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  by_cases hfin : Finite A
  · have _ : Finite (Ultrafilter A) :=
      Finite.of_injective (fun u : Ultrafilter A ↦ u.toFilter.sets)
        (Filter.sets_injective.comp Ultrafilter.coe_injective)
    exact @FirstOrder.Language.IsLambdaSaturated.of_finite Language.graph
      (Ultrafilter A) R.ultrafilterExtension.toGraphStructure _
      ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀))
  have _ : Infinite A := not_finite_iff_infinite.mp hfin
  rw [FirstOrder.Language.isLambdaSaturated_iff_forall_directed_one_type]
  intro J hJ a p h_top h_inf h_sat
  let κ : Cardinal.{u} := max ((2 : Cardinal.{u}) ^ ℵ₀) ((2 : Cardinal.{u}) ^ #A)
  have hκ : ℵ₀ ≤ κ := le_trans (le_of_lt (Cardinal.cantor ℵ₀)) (le_max_left _ _)
  have hJ_lt : #J < (2 : Cardinal.{u}) ^ κ :=
    lt_of_lt_of_le hJ (Cardinal.power_le_power_left (by simp) (le_max_left _ _))
  obtain ⟨I, D, hD⟩ := exists_isRegularUltrafilter κ
  have hD_2A : IsRegularUltrafilter D ((2 : Cardinal.{u}) ^ #A) := hD.mono (le_max_right _ _)
  obtain ⟨f, hf_pure, hf_iso⟩ := exists_flatToSharpElementary hR hD_2A
  let IInf := infDegreeNodes R
  let L_dec : Language.{u, 0} := decomposedLang IInf
  let _ : L_dec.Structure (Ultrafilter A) := structFlat R
  let _ : L_dec.Structure (Language.Ultrapower.{u, u} D A) := structSharp R D
  let p_sharp : Set (L_dec.Formula (J ⊕ Unit)) := toDecomposedFormula IInf '' p
  have hp_top : ⊤ ∈ p_sharp := ⟨⊤, h_top, toDecomposedFormula_top _⟩
  have hp_inf : ∀ φ ∈ p_sharp, ∀ ψ ∈ p_sharp, φ ⊓ ψ ∈ p_sharp := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    exact ⟨φ ⊓ ψ, h_inf φ hφ ψ hψ, toDecomposedFormula_inf _ φ ψ⟩
  have hp_sat_sharp : ∀ φ ∈ p_sharp,
      ∃ x : Language.Ultrapower.{u, u} D A,
        @Formula.Realize L_dec (Language.Ultrapower.{u, u} D A) (structSharp R D)
          (J ⊕ Unit) φ (Sum.elim (f ∘ a) fun _ ↦ x) := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨u, hu⟩ := h_sat φ hφ
    have hflat := (realize_toDecomposedFormula_flat R φ (Sum.elim a fun _ ↦ u)).mpr hu
    refine ⟨f u, ?_⟩
    have hvec : (f ∘ (Sum.elim a fun _ : Unit ↦ u)) = Sum.elim (f ∘ a) fun _ : Unit ↦ f u := by
      ext z; cases z <;> rfl
    rw [← hvec]
    exact (f.map_formula (toDecomposedFormula IInf φ) (Sum.elim a fun _ ↦ u)).mpr hflat
  obtain ⟨b, hb_real⟩ :=
    (isLambdaSaturated_structSharp hR D hκ hD).exists_realize_of_directed_one_type
      hJ_lt (f ∘ a) p_sharp hp_top hp_inf hp_sat_sharp
  by_cases hb_range : b ∈ Set.range f
  · obtain ⟨c, rfl⟩ := hb_range
    refine ⟨c, fun φ hφ ↦ ?_⟩
    have h1 := hb_real (toDecomposedFormula IInf φ) ⟨φ, hφ, rfl⟩
    have hvec : (f ∘ (Sum.elim a fun _ : Unit ↦ c)) = Sum.elim (f ∘ a) fun _ : Unit ↦ f c := by
      ext z; cases z <;> rfl
    rw [← hvec] at h1
    have h2 := (f.map_formula (toDecomposedFormula IInf φ) (Sum.elim a fun _ ↦ c)).mp h1
    exact (realize_toDecomposedFormula_flat R φ (Sum.elim a fun _ ↦ c)).mp h2
  · have hb_nondiag : ∀ w : A, b ≠ Language.Ultrapower.const D w := fun w heq ↦
      hb_range ⟨pure w, (hf_pure w).trans heq.symm⟩
    let S_ue := (boundedPart R).ultrafilterExtension
    let P_ue := (infEdges R).ultrafilterExtension
    let d_ue : IInf → Ultrafilter A := fun t ↦ pure t.1
    let S_star := ultrapowerRel (boundedPart R) D
    let P_star := ultrapowerRel (infEdges R) D
    let d_star : IInf → Language.Ultrapower.{u, u} D A :=
      fun t ↦ Language.Ultrapower.const D t.1
    let CompSet := {S : Set (Ultrafilter A) |
      ∃ u : Ultrafilter A, (∀ w : A, u ≠ pure w) ∧
        Nonempty (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u b) ∧
        reachOmega S_ue u = S}
    have hComp_card : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
        Cardinal.lift.{u, u} #CompSet := lemma_26_ii hR D b hb_nondiag
    have hdiff_nonempty : (CompSet \ Set.range fun j : J ↦ reachOmega S_ue (a j)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hBad_lt : Cardinal.lift.{u, u} #(Set.range fun j : J ↦ reachOmega S_ue (a j)) <
          (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
        rw [Cardinal.lift_id]; exact lt_of_le_of_lt Cardinal.mk_range_le hJ
      exact not_lt_of_ge (hComp_card.trans (Cardinal.lift_le.{u, u}.mpr
        (Cardinal.mk_le_of_injective (Set.inclusion_injective hempty)))) hBad_lt
    obtain ⟨S₀, ⟨u₁, hu₁_nondiag, ⟨η_u₁_b⟩, hu₁_S⟩, hS₀_notBad⟩ := hdiff_nonempty
    have hu₁_avoid : ∀ j : J, reachOmega S_ue u₁ ≠ reachOmega S_ue (a j) :=
      fun j heq ↦ hS₀_notBad ⟨j, heq.symm.trans hu₁_S⟩
    obtain ⟨η_u₁_fu₁⟩ := hf_iso u₁
    let η : PointedPOmegaIso S_star P_star d_star S_star P_star d_star (f u₁) b :=
      η_u₁_fu₁.symm.trans η_u₁_b
    have hfu₁_ne_d : ∀ t : IInf, f u₁ ≠ d_star t := fun t heq ↦
      hu₁_nondiag t.1 (f.injective (heq.trans (hf_pure t.1).symm))
    have hb_ne_d : ∀ t : IInf, b ≠ d_star t := fun t ↦ hb_nondiag t.1
    have hS_ue_bdd : IsBoundedWith S_ue d := (isBoundedWith_boundedPart hR).ultrafilterExtension
    have hne_comp : reachOmega S_star (f u₁) ≠ reachOmega S_star b := fun heq ↦
      notMem_reachOmega_of_notMem_range (structSharp R D) hS_ue_bdd f u₁ hb_range
        (heq ▸ mem_reachOmega_self S_star (f u₁))
    let σ := swapOmegaComponentEquiv (structSharp_hd_iso R D) (structSharp_P_endpoints D)
      hfu₁_ne_d hb_ne_d hne_comp η
    have hσ_fu₁ : σ (f u₁) = b := by
      have hself : f u₁ ∈ reachOmega S_star (f u₁) := mem_reachOmega_self S_star (f u₁)
      change (if h1 : f u₁ ∈ reachOmega S_star (f u₁) then
        (η.toOmegaIso ⟨f u₁, h1⟩ : Language.Ultrapower.{u, u} D A) else _) = b
      rw [dite_eq_left hself]
      exact congrArg Subtype.val η.apply_root
    have hσ_ai : ∀ j : J, σ (f (a j)) = f (a j) := by
      intro j
      have hnot₁ : f (a j) ∉ reachOmega S_star (f u₁) :=
        notMem_reachOmega_elementary_of_disjoint (structSharp R D) f (hu₁_avoid j)
      have hnot₂ : f (a j) ∉ reachOmega S_star b :=
        notMem_reachOmega_of_notMem_range (structSharp R D) hS_ue_bdd f (a j) hb_range
      change (if h1 : f (a j) ∈ reachOmega S_star (f u₁) then _ else
        if h2 : f (a j) ∈ reachOmega S_star b then _ else f (a j)) = f (a j)
      rw [dite_eq_right hnot₁, dite_eq_right hnot₂]
    refine ⟨u₁, fun φ hφ ↦ ?_⟩
    have h1 := hb_real (toDecomposedFormula IInf φ) ⟨φ, hφ, rfl⟩
    have hvecσ : (σ ∘ (Sum.elim (f ∘ a) fun _ : Unit ↦ f u₁)) =
        Sum.elim (f ∘ a) fun _ : Unit ↦ b := by
      ext (j | _) <;> [exact hσ_ai j; exact hσ_fu₁]
    rw [← hvecσ] at h1
    have h2 := (@FirstOrder.Language.ElementaryEmbedding.map_formula L_dec
      (Language.Ultrapower.{u, u} D A) (Language.Ultrapower.{u, u} D A)
      (structSharp R D) (structSharp R D)
      (@FirstOrder.Language.Equiv.toElementaryEmbedding L_dec
        (Language.Ultrapower.{u, u} D A) (Language.Ultrapower.{u, u} D A)
        (structSharp R D) (structSharp R D) σ)
      (J ⊕ Unit) (toDecomposedFormula IInf φ)
      (Sum.elim (f ∘ a) fun _ ↦ f u₁)).mp h1
    have h2_inst : Formula.Realize (toDecomposedFormula IInf φ)
        (⇑f ∘ Sum.elim a fun _ ↦ u₁) := by
      convert h2 using 2; ext z; cases z <;> rfl
    have h3 := (f.map_formula (toDecomposedFormula IInf φ)
      (Sum.elim a fun _ ↦ u₁)).mp h2_inst
    exact (realize_toDecomposedFormula_flat R φ (Sum.elim a fun _ ↦ u₁)).mp h3

end RegularUltrapowerSaturation

/-! ### Isomorphism for Countable Almost Bounded Structures (Corollary) -/

section CountableUltrapowerCorollary

private lemma graph_elementaryEquivalent_ue_ultrapower {A I : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] (D : Ultrafilter I) :
    @FirstOrder.Language.ElementarilyEquivalent Language.graph
      (Ultrafilter A) (Language.Ultrapower.{u, u} D A)
      R.ultrafilterExtension.toGraphStructure (ultrapowerRel R D).toGraphStructure := by
  let _ : Language.graph.Structure A := R.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower.{u, u} D A) :=
    (ultrapowerRel R D).toGraphStructure
  obtain ⟨I₀, D₀, hD₀⟩ := exists_isRegularUltrafilter ((2 : Cardinal.{u}) ^ #A)
  obtain ⟨⟨f_ue, _⟩, _⟩ := thm_almost_bounded hR hD₀
  have hstr : (ultrapowerRel R D).toGraphStructure =
      (FirstOrder.Language.Ultraproduct.structure :
        Language.graph.Structure ((D : Filter I).Product (fun _ ↦ A))) := by
    ext n fn x
    · exact isEmptyElim fn
    · match n, fn with
      | 2, .adj =>
        obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep (x 0)
        obtain ⟨a₁, ha₁⟩ := Quotient.exists_rep (x 1)
        have hvec : x = fun j : Fin 2 ↦ ((![a₀, a₁] j : I → A) : Language.Ultrapower D A) := by
          ext j
          fin_cases j
          · exact ha₀.symm
          · exact ha₁.symm
        rw [hvec]
        change ((a₀ : Language.Ultrapower D A), (a₁ : Language.Ultrapower D A)) ∈
            ultrapowerRel R D ↔ {i : I | (a₀ i, a₁ i) ∈ R} ∈ (D : Filter I)
        rfl
  let f_star : A ↪ₑ[Language.graph] Language.Ultrapower.{u, u} D A :=
    Eq.mp (congrArg (fun s ↦ @FirstOrder.Language.ElementaryEmbedding Language.graph
        A (Language.Ultrapower.{u, u} D A) R.toGraphStructure s) hstr.symm)
      (FirstOrder.Language.Ultrapower.elementaryEmbedding Language.graph A D)
  exact f_ue.elementarilyEquivalent.symm.trans f_star.elementarilyEquivalent

private lemma card_countable_ultrapower_le {A I : Type u} [Countable A]
    (D : Ultrafilter I) (hI_inf : ℵ₀ ≤ #I) :
    #(Language.Ultrapower.{u, u} D A) ≤ (2 : Cardinal.{u}) ^ #I := by
  calc #(Language.Ultrapower.{u, u} D A)
      ≤ #(I → A) := Cardinal.mk_quotient_le
    _ = (#A) ^ #I := by simp
    _ ≤ ℵ₀ ^ #I := Cardinal.power_le_power_right Cardinal.mk_le_aleph0
    _ ≤ ((2 : Cardinal.{u}) ^ ℵ₀) ^ #I :=
        Cardinal.power_le_power_right (le_of_lt (Cardinal.cantor ℵ₀))
    _ = (2 : Cardinal.{u}) ^ (ℵ₀ * #I) := Cardinal.power_mul.symm
    _ = (2 : Cardinal.{u}) ^ #I := by rw [Cardinal.aleph0_mul_eq hI_inf]

/-- Corollary (`main.tex:904`): if $\mathcal{A} = \langle A, R \rangle$ is countable and almost
bounded, and $\mathcal{A}^* = \mathcal{A}^I / D$ is a regular ultrapower with
$|\mathcal{A}^*| = |\beta A|$, then $\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^*$. -/
theorem cor_countable_ultrapower_iso {A I : Type u} {R : SetRel A A} {d : ℕ}
    [Countable A] (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) (hD : IsRegularUltrafilter D (#I))
    (hcard : #(Language.Ultrapower.{u, u} D A) = #(Ultrafilter A)) :
    Nonempty (@FirstOrder.Language.Equiv Language.graph
      (Ultrafilter A) (Language.Ultrapower.{u, u} D A)
      R.ultrafilterExtension.toGraphStructure (ultrapowerRel R D).toGraphStructure) := by
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower.{u, u} D A) :=
    (ultrapowerRel R D).toGraphStructure
  have helem := graph_elementaryEquivalent_ue_ultrapower hR D
  by_cases hfin : Finite A
  · have _ : Finite (Ultrafilter A) :=
      Finite.of_injective (fun u : Ultrafilter A ↦ u.toFilter.sets)
        (Filter.sets_injective.comp Ultrafilter.coe_injective)
    have _ : Finite (Language.Ultrapower.{u, u} D A) :=
      Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.lt_aleph0_of_finite (Ultrafilter A))
    exact isSaturated_nonempty_equiv_of_elementarilyEquivalent
      (FirstOrder.Language.isSaturated_iff.mpr (FirstOrder.Language.IsLambdaSaturated.of_finite _))
      (FirstOrder.Language.isSaturated_iff.mpr (FirstOrder.Language.IsLambdaSaturated.of_finite _))
      hcard.symm helem
  have _ : Infinite A := not_finite_iff_infinite.mp hfin
  have hA_card : #A = ℵ₀ := Cardinal.mk_eq_aleph0 A
  have hUE_card : #(Ultrafilter A) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, hA_card]
  have hI_inf : ℵ₀ ≤ #I := by
    by_contra hI_fin
    push Not at hI_fin
    have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI_fin
    have hle_aleph0 : #(Language.Ultrapower.{u, u} D A) ≤ ℵ₀ :=
      Cardinal.mk_quotient_le.trans Cardinal.mk_le_aleph0
    rw [hcard, hUE_card] at hle_aleph0
    exact not_lt_of_ge hle_aleph0
      (lt_trans (Cardinal.cantor ℵ₀) (Cardinal.cantor ((2 : Cardinal.{u}) ^ ℵ₀)))
  have hsat_ue : Language.graph.IsSaturated (Ultrafilter A) := by
    rw [FirstOrder.Language.isSaturated_iff, hUE_card]
    exact thm_sat_ue hR
  have hsat_star : Language.graph.IsSaturated (Language.Ultrapower.{u, u} D A) := by
    rw [FirstOrder.Language.isSaturated_iff]
    exact (thm_sat_ultrapower hR D hI_inf hD).mono (card_countable_ultrapower_le D hI_inf)
  exact isSaturated_nonempty_equiv_of_elementarilyEquivalent hsat_ue hsat_star hcard.symm helem

/-- Special case of the Corollary (`main.tex:362`): whenever $\mathcal{A}$ is countable and almost
bounded, $|I| = 2^{\aleph_0}$, and $D$ is a regular ultrafilter on $I$, then
$\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^I / D$. -/
theorem cor_countable_ultrapower_iso_of_mk_eq {A I : Type u} {R : SetRel A A} {d : ℕ}
    [Countable A] [Infinite A] (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) (hI : #I = (2 : Cardinal.{u}) ^ ℵ₀)
    (hD : IsRegularUltrafilter D (#I)) :
    Nonempty (@FirstOrder.Language.Equiv Language.graph
      (Ultrafilter A) (Language.Ultrapower.{u, u} D A)
      R.ultrafilterExtension.toGraphStructure (ultrapowerRel R D).toGraphStructure) := by
  have hI_inf : ℵ₀ ≤ #I := by rw [hI]; exact le_of_lt (Cardinal.cantor ℵ₀)
  have hUE_card : #(Ultrafilter A) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_eq_aleph0 A]
  have hStar_le :
      #(Language.Ultrapower.{u, u} D A) ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    hI ▸ card_countable_ultrapower_le D hI_inf
  have hStar_ge : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
      #(Language.Ultrapower.{u, u} D A) := by
    have hge := hD.card_ultraproduct_ge (fun _ : I ↦ (Set.univ : Set A)) (fun _ ↦ by simp)
    rw [Cardinal.lift_id, Cardinal.lift_id, hI] at hge
    exact hge.trans (Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective)
  exact cor_countable_ultrapower_iso hR D hD
    ((le_antisymm hStar_le hStar_ge).trans hUE_card.symm)

end CountableUltrapowerCorollary

end Papers.arxiv_2502_09451
