module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2505_06130.Defs
public import Papers.arxiv_2505_06130.MultiplierSubgroups

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Torsion in Free Products and Pride Groups

This module formalizes the characterization of finite-order elements in free products and
Proposition `Proposition: Pride groups quasi-Burnside` from Section 1 of Daan Heus, *"Powers of
commutators in infinite groups"* (`arXiv:2505.06130v1`), showing that Pride's groups
$P_n = \langle a, b, c \mid [a, b] = c, \, c^n = 1 \rangle$ ($n \geq 2$) are quasi-Burnside and
quasi-Honda.

## Main declarations

* `Papers.«arxiv-2505.06130».CoprodI.isConj_of_of_isOfFinOrder_of_ne_one`,
  `Papers.«arxiv-2505.06130».CoprodI.isConj_of_of_isOfFinOrder`: Serre's theorem that every
  finite-order element in a free product `Monoid.CoprodI G` is conjugate to an element of a
  factor `G i`.
* `Papers.«arxiv-2505.06130».prideRelators`, `Papers.«arxiv-2505.06130».PrideGroup`,
  `Papers.«arxiv-2505.06130».PrideGroup.a`, `Papers.«arxiv-2505.06130».PrideGroup.b`,
  `Papers.«arxiv-2505.06130».PrideGroup.c`, `Papers.«arxiv-2505.06130».PrideGroup.lift`:
  presentation and universal property of Pride's group $P_n$.
* `Papers.«arxiv-2505.06130».PrideFactor`, `Papers.«arxiv-2505.06130».PrideBaseGroup`,
  `Papers.«arxiv-2505.06130».prideShiftAut`, `Papers.«arxiv-2505.06130».prideAction`,
  `Papers.«arxiv-2505.06130».prideSemidirectEquiv`,
  `Papers.«arxiv-2505.06130».prideBaseAbHom`: semidirect product decomposition
  $A_n \rtimes \langle a \rangle \simeq^* P_n$ and abelianization criterion on $A_n$.
* `Papers.«arxiv-2505.06130».PrideGroup.isConj_c_pow_of_isOfFinOrder`,
  `Papers.«arxiv-2505.06130».isQuasiBurnside_prideGroup`,
  `Papers.«arxiv-2505.06130».isQuasiHonda_prideGroup`: classification of torsion elements in $P_n$
  and proof that $P_n$ is quasi-Burnside and quasi-Honda for all $n \geq 2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`, lines 205–225):
* Serre §I.1.3 Prop. 2 Cor. 1 (`main.tex:219`):
  `CoprodI.isConj_of_of_isOfFinOrder_of_ne_one`, `CoprodI.isConj_of_of_isOfFinOrder`.
* Presentation of $P_n$ (`main.tex:205`): `prideRelators`, `PrideGroup`, `PrideGroup.a`,
  `PrideGroup.b`, `PrideGroup.c`, `PrideGroup.commutator_a_b`, `PrideGroup.c_pow`,
  `PrideGroup.hom_ext`, `PrideGroup.lift`.
* Semidirect product $A_n \rtimes \langle a \rangle \simeq^* P_n$ (`main.tex:215–222`):
  `PrideFactor`, `PrideBaseGroup`, `prideB`, `prideC`, `prideShiftAut`, `prideAction`,
  `prideSemidirectEquiv`, `prideBaseAbHom`, `PrideGroup.isConj_c_pow_of_isOfFinOrder`.
* `\label{Proposition: Pride groups quasi-Burnside}` (`main.tex:207–210`):
  `isQuasiBurnside_prideGroup`, `isQuasiHonda_prideGroup`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u

open scoped commutatorElement

/-! ### Torsion Elements in Free Products -/

section FreeProductTorsion

private noncomputable def neWordPow {ι : Type u} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (nw : Monoid.CoprodI.NeWord G i j) (hij : i ≠ j) :
    ℕ → Monoid.CoprodI.NeWord G i j
  | 0 => nw
  | k + 1 => Monoid.CoprodI.NeWord.append (neWordPow nw hij k) hij.symm nw

private lemma neWordPow_prod {ι : Type u} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (nw : Monoid.CoprodI.NeWord G i j) (hij : i ≠ j) (k : ℕ) :
    (neWordPow nw hij k).prod = nw.prod ^ (k + 1) := by
  induction k with
  | zero => simp [neWordPow]
  | succ k ih =>
    simp only [neWordPow, Monoid.CoprodI.NeWord.append_prod, ih, pow_succ]

private lemma not_isOfFinOrder_of_neWord_ne {ι : Type u} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (nw : Monoid.CoprodI.NeWord G i j) (hij : i ≠ j) : ¬ IsOfFinOrder nw.prod := by
  classical
  intro hfin
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have h1 := congrArg (fun x ↦ (Monoid.CoprodI.Word.equiv x).toList) hm_pow
  rw [← neWordPow_prod nw hij k] at h1
  have heq_word : Monoid.CoprodI.Word.equiv (neWordPow nw hij k).prod =
      (neWordPow nw hij k).toWord :=
    Monoid.CoprodI.Word.equiv.apply_symm_apply (neWordPow nw hij k).toWord
  have hone_word : Monoid.CoprodI.Word.equiv (1 : Monoid.CoprodI G) =
      Monoid.CoprodI.Word.empty :=
    Monoid.CoprodI.Word.equiv.apply_symm_apply Monoid.CoprodI.Word.empty
  rw [heq_word, hone_word] at h1
  exact (neWordPow nw hij k).toList_ne_nil h1

private lemma isChain_left_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => exact List.isChain_nil
  | cons a l₁ ih =>
    cases l₁ with
    | nil => exact List.isChain_singleton a
    | cons b l₁ =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      rw [List.isChain_cons_cons]
      exact ⟨h.1, ih h.2⟩

private lemma exists_conj_shorter_of_two_le_length {ι : Type u} [DecidableEq ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    {g : Monoid.CoprodI G} (hg : IsOfFinOrder g)
    (hlen : 2 ≤ (Monoid.CoprodI.Word.equiv g).toList.length) :
    ∃ g' : Monoid.CoprodI G, IsConj g g' ∧ IsOfFinOrder g' ∧ g' ≠ 1 ∧
      (Monoid.CoprodI.Word.equiv g').toList.length <
        (Monoid.CoprodI.Word.equiv g).toList.length := by
  set w := Monoid.CoprodI.Word.equiv g
  have hw_prod : w.prod = g := Monoid.CoprodI.Word.equiv.symm_apply_apply g
  rcases hlist : w.toList with _ | ⟨hd, tl⟩
  · simp [hlist] at hlen
  · have htl : tl ≠ [] := by
      rintro rfl
      simp [hlist] at hlen
    have htl_decomp : tl = tl.dropLast ++ [tl.getLast htl] :=
      (List.dropLast_append_getLast htl).symm
    set mid := tl.dropLast
    set lst := tl.getLast htl
    have hw_list : w.toList = hd :: (mid ++ [lst]) := by
      rw [hlist, htl_decomp]
    have hw_len : (hd :: tl).length = mid.length + 2 := by
      have htl_len : tl.length = mid.length + 1 := by
        simpa [mid] using congrArg List.length htl_decomp
      simp [htl_len]
    by_cases hij : hd.1 = lst.1
    · set i : ι := hd.1
      set a : G i := hd.2
      set b : G i := hij ▸ lst.2
      have hlst_eq : lst = ⟨i, b⟩ := by
        rcases lst with ⟨j, y⟩
        dsimp [i, b] at hij ⊢
        subst hij
        rfl
      have hhd_eq : hd = ⟨i, a⟩ := rfl
      have hw_list' : w.toList = ⟨i, a⟩ :: (mid ++ [⟨i, b⟩]) := by
        rw [hw_list, hhd_eq, hlst_eq]
      have hmid_ne_one : ∀ l ∈ mid, l.2 ≠ 1 := by
        intro l hl
        exact w.ne_one l
          (by rw [hw_list']; exact List.mem_cons_of_mem _ (List.mem_append_left _ hl))
      have hw_chain := w.chain_ne
      rw [hw_list', List.isChain_cons] at hw_chain
      have hmid_chain : mid.IsChain (fun l l' ↦ l.1 ≠ l'.1) :=
        isChain_left_of_append hw_chain.2
      let wMid : Monoid.CoprodI.Word G := ⟨mid, hmid_ne_one, hmid_chain⟩
      have hg_eq : g = Monoid.CoprodI.of a * wMid.prod * Monoid.CoprodI.of b := by
        rw [← hw_prod, Monoid.CoprodI.Word.prod, hw_list', List.map_cons, List.map_append,
          List.map_singleton, List.prod_cons, List.prod_append, List.prod_singleton, mul_assoc]
        rfl
      let g' : Monoid.CoprodI G := (Monoid.CoprodI.of a)⁻¹ * g * Monoid.CoprodI.of a
      have hconj : IsConj g g' :=
        isConj_iff.mpr ⟨(Monoid.CoprodI.of a)⁻¹, by simp [g', mul_assoc]⟩
      have hg'_fin : IsOfFinOrder g' := by
        rw [isOfFinOrder_iff_pow_eq_one] at hg ⊢
        obtain ⟨m, hm_pos, hm_pow⟩ := hg
        refine ⟨m, hm_pos, ?_⟩
        dsimp [g']
        rw [show (Monoid.CoprodI.of a)⁻¹ * g * Monoid.CoprodI.of a =
          (Monoid.CoprodI.of a)⁻¹ * g * ((Monoid.CoprodI.of a)⁻¹)⁻¹ by rw [inv_inv],
          conj_pow, hm_pow, mul_one, mul_inv_cancel]
      have hg'_ne : g' ≠ 1 := by
        intro hg'1
        have hg1 : g = 1 := by
          calc g = Monoid.CoprodI.of a * g' * (Monoid.CoprodI.of a)⁻¹ := by
                simp [g', mul_assoc]
            _ = 1 := by rw [hg'1, mul_one, mul_inv_cancel]
        have hw1 : w = Monoid.CoprodI.Word.empty := by
          rw [show w = Monoid.CoprodI.Word.equiv g from rfl, hg1]
          exact Monoid.CoprodI.Word.equiv.apply_symm_apply Monoid.CoprodI.Word.empty
        have : w.toList.length = 0 := by simp [hw1]
        omega
      have hg'_eq : g' = wMid.prod * Monoid.CoprodI.of (b * a) := by
        dsimp [g']
        calc (Monoid.CoprodI.of a)⁻¹ * g * Monoid.CoprodI.of a
            = (Monoid.CoprodI.of a)⁻¹ *
                (Monoid.CoprodI.of a * wMid.prod * Monoid.CoprodI.of b) * Monoid.CoprodI.of a := by
              rw [hg_eq]
          _ = wMid.prod * (Monoid.CoprodI.of b * Monoid.CoprodI.of a) := by
              simp [mul_assoc]
          _ = wMid.prod * Monoid.CoprodI.of (b * a) := by
              rw [map_mul]
      refine ⟨g', hconj, hg'_fin, hg'_ne, ?_⟩
      by_cases hba : b * a = 1
      · have hg'_mid : g' = wMid.prod := by
          rw [hg'_eq, hba, map_one, mul_one]
        have heq_mid : Monoid.CoprodI.Word.equiv g' = wMid := by
          rw [hg'_mid]
          exact Monoid.CoprodI.Word.equiv.apply_symm_apply wMid
        rw [heq_mid, hw_len]
        dsimp [wMid]
        omega
      · have hchain_ba :
            (mid ++ [(⟨i, b * a⟩ : Σ idx, G idx)]).IsChain (fun l l' ↦ l.1 ≠ l'.1) := by
          have hmap : (mid ++ [(⟨i, b * a⟩ : Σ idx, G idx)]).map Sigma.fst =
              (mid ++ [(⟨i, b⟩ : Σ idx, G idx)]).map Sigma.fst := by
            simp
          rw [← List.isChain_map Sigma.fst, hmap, List.isChain_map Sigma.fst]
          exact hw_chain.2
        let w' : Monoid.CoprodI.Word G :=
          { toList := mid ++ [(⟨i, b * a⟩ : Σ idx, G idx)]
            ne_one := by
              intro l hl
              rcases List.mem_append.mp hl with hl | hl
              · exact hmid_ne_one l hl
              · simp only [List.mem_singleton] at hl
                subst hl
                exact hba
            chain_ne := hchain_ba }
        have hw'_prod : w'.prod = g' := by
          rw [hg'_eq]
          simp [w', wMid, Monoid.CoprodI.Word.prod]
        have heq_w' : Monoid.CoprodI.Word.equiv g' = w' := by
          rw [← hw'_prod]
          exact Monoid.CoprodI.Word.equiv.apply_symm_apply w'
        rw [heq_w', hw_len]
        dsimp [w']
        simp
    · exfalso
      have hw_ne : w ≠ Monoid.CoprodI.Word.empty := by
        intro h
        simp [h] at hlen
      obtain ⟨i, j, nw, hnw⟩ := Monoid.CoprodI.NeWord.of_word w hw_ne
      have hhead : w.toList.head? = some ⟨i, nw.head⟩ := by
        rw [← hnw]
        exact nw.toList_head?
      have hlast : w.toList.getLast? = some ⟨j, nw.last⟩ := by
        rw [← hnw]
        exact nw.toList_getLast?
      rw [hw_list, List.head?_cons, Option.some.injEq] at hhead
      have hw_last : (hd :: (mid ++ [lst])).getLast? = some lst := by
        rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp
      rw [hw_list, hw_last, Option.some.injEq] at hlast
      have hi : hd.1 = i := congrArg Sigma.fst hhead
      have hj : lst.1 = j := congrArg Sigma.fst hlast
      have hij' : i ≠ j := by rwa [← hi, ← hj]
      have hnw_prod : nw.prod = g := by
        rw [Monoid.CoprodI.NeWord.prod, hnw, hw_prod]
      exact not_isOfFinOrder_of_neWord_ne nw hij' (hnw_prod.symm ▸ hg)

/-- Serre's torsion theorem for free products (§I.1.3 Prop. 2 Cor. 1): every non-identity
finite-order element in a free product `Monoid.CoprodI G` is conjugate to an element of one of the
factors `G i`. -/
theorem CoprodI.isConj_of_of_isOfFinOrder_of_ne_one {ι : Type u}
    {G : ι → Type*} [∀ i, Group (G i)] {g : Monoid.CoprodI G}
    (hg : IsOfFinOrder g) (hg1 : g ≠ 1) :
    ∃ (i : ι) (x : G i), IsConj g (Monoid.CoprodI.of x) := by
  classical
  suffices h : ∀ (n : ℕ) (g : Monoid.CoprodI G),
      (Monoid.CoprodI.Word.equiv g).toList.length = n → IsOfFinOrder g → g ≠ 1 →
      ∃ (i : ι) (x : G i), IsConj g (Monoid.CoprodI.of x) from
    h _ g rfl hg hg1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g hn hg hg1
    rcases n with _ | _ | k
    · exfalso
      have hw_empty : Monoid.CoprodI.Word.equiv g = Monoid.CoprodI.Word.empty := by
        ext1
        exact List.eq_nil_of_length_eq_zero hn
      have hg_eq : g = 1 := by
        have := congrArg Monoid.CoprodI.Word.equiv.symm hw_empty
        rwa [Monoid.CoprodI.Word.equiv.symm_apply_apply] at this
      exact hg1 hg_eq
    · rcases hlist : (Monoid.CoprodI.Word.equiv g).toList with _ | ⟨⟨i, x⟩, tl⟩
      · simp [hlist] at hn
      · have htl : tl = [] := by
          rw [hlist] at hn
          exact List.eq_nil_of_length_eq_zero (by simpa using hn)
        have hg_eq : g = Monoid.CoprodI.of x := by
          have hprod : (Monoid.CoprodI.Word.equiv g).prod = g :=
            Monoid.CoprodI.Word.equiv.symm_apply_apply g
          rw [← hprod, Monoid.CoprodI.Word.prod, hlist, htl]
          simp
        exact ⟨i, x, hg_eq ▸ IsConj.refl _⟩
    · obtain ⟨g', hconj, hg'_fin, hg'_ne, hlt⟩ :=
        exists_conj_shorter_of_two_le_length hg (by omega)
      rw [hn] at hlt
      obtain ⟨i, x, hx⟩ := ih _ hlt g' rfl hg'_fin hg'_ne
      exact ⟨i, x, hconj.trans hx⟩

/-- When the index type `ι` is nonempty, every finite-order element in `Monoid.CoprodI G`
(including `1`) is conjugate to an element of some factor `G i`. -/
theorem CoprodI.isConj_of_of_isOfFinOrder {ι : Type u} [Nonempty ι]
    {G : ι → Type*} [∀ i, Group (G i)] {g : Monoid.CoprodI G} (hg : IsOfFinOrder g) :
    ∃ (i : ι) (x : G i), IsConj g (Monoid.CoprodI.of x) := by
  by_cases hg1 : g = 1
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, 1, by simp [hg1]⟩
  · exact CoprodI.isConj_of_of_isOfFinOrder_of_ne_one hg hg1

end FreeProductTorsion

/-! ### Pride's Group $P_n$ -/

/-- The defining relators `{⁅a, b⁆ * c⁻¹, c ^ n}` in `FreeGroup (Fin 3)` for Pride's group
$P_n = \langle a, b, c \mid [a, b] = c, \, c^n = 1 \rangle$. -/
@[expose] def prideRelators (n : ℕ) : Set (FreeGroup (Fin 3)) :=
  {⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆ * (FreeGroup.of (2 : Fin 3))⁻¹,
    FreeGroup.of (2 : Fin 3) ^ n}

/-- Pride's group $P_n = \langle a, b, c \mid [a, b] = c, \, c^n = 1 \rangle$. -/
abbrev PrideGroup (n : ℕ) : Type :=
  PresentedGroup (prideRelators n)

namespace PrideGroup

variable (n : ℕ)

/-- The first distinguished generator `a` of `PrideGroup n`. -/
@[expose] def a : PrideGroup n := PresentedGroup.of 0

/-- The second distinguished generator `b` of `PrideGroup n`. -/
@[expose] def b : PrideGroup n := PresentedGroup.of 1

/-- The third distinguished generator `c` of `PrideGroup n`, satisfying `⁅a, b⁆ = c` and
`c ^ n = 1`. -/
@[expose] def c : PrideGroup n := PresentedGroup.of 2

@[simp] theorem commutator_a_b : ⁅a n, b n⁆ = c n := by
  apply mul_inv_eq_one.mp
  simp only [a, b, c, PresentedGroup.of]
  rw [← map_commutatorElement, ← map_inv, ← map_mul]
  exact PresentedGroup.one_of_mem (by simp [prideRelators])

@[simp] theorem c_pow : c n ^ n = 1 := by
  rw [c, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [prideRelators])

/-- The order of `c n` divides `n`. -/
theorem orderOf_c_dvd : orderOf (c n) ∣ n :=
  orderOf_dvd_of_pow_eq_one (c_pow n)

@[simp] theorem closure_a_b_c : Subgroup.closure {a n, b n, c n} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ PresentedGroup.generated_by _ _ (fun j ↦ ?_) g
  fin_cases j
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Subgroup.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- A monoid homomorphism out of `PrideGroup n` is determined by its values on `a`, `b`, and `c`. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {f g : PrideGroup n →* M}
    (ha : f (a n) = g (a n)) (hb : f (b n) = g (b n)) (hc : f (c n) = g (c n)) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_a_b_c n) <| by
    rintro _ (rfl | rfl | rfl) <;> assumption

variable {n}

/-- Universal property of `PrideGroup n`: elements `ga, gb, gc ∈ G` with `⁅ga, gb⁆ = gc` and
`gc ^ n = 1` induce a unique group homomorphism `PrideGroup n →* G`. -/
def lift {G : Type*} [Group G] (ga gb gc : G) (hcomm : ⁅ga, gb⁆ = gc) (hc : gc ^ n = 1) :
    PrideGroup n →* G :=
  PresentedGroup.toGroup (f := fun | (0 : Fin 3) => ga | 1 => gb | 2 => gc) <| by
    rintro _ (rfl | rfl) <;> simp [hcomm, hc]

@[simp] theorem lift_a {G : Type*} [Group G] (ga gb gc : G) (hcomm : ⁅ga, gb⁆ = gc)
    (hc : gc ^ n = 1) : lift ga gb gc hcomm hc (a n) = ga :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_b {G : Type*} [Group G] (ga gb gc : G) (hcomm : ⁅ga, gb⁆ = gc)
    (hc : gc ^ n = 1) : lift ga gb gc hcomm hc (b n) = gb :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_c {G : Type*} [Group G] (ga gb gc : G) (hcomm : ⁅ga, gb⁆ = gc)
    (hc : gc ^ n = 1) : lift ga gb gc hcomm hc (c n) = gc :=
  PresentedGroup.toGroup.of _

end PrideGroup

/-! ### Semidirect Product Decomposition $A_n \rtimes \langle a \rangle \simeq^* P_n$ -/

/-- Factor family for the free product $A_n = (\coprod_{i \in \mathbb{Z}} \langle c_i \rangle) *
\langle b \rangle$: `none` indexes $\langle b \rangle \cong \mathbb{Z}$ and `some i` indexes
$\langle c_i \rangle \cong \mathbb{Z}/n\mathbb{Z}$. -/
abbrev PrideFactor (n : ℕ) : Option ℤ → Type
  | none => Multiplicative ℤ
  | some _ => Multiplicative (ZMod n)

instance instGroupPrideFactor (n : ℕ) (idx : Option ℤ) : Group (PrideFactor n idx) :=
  match idx with
  | none => inferInstanceAs (Group (Multiplicative ℤ))
  | some _ => inferInstanceAs (Group (Multiplicative (ZMod n)))

/-- The normal subgroup $A_n = (\coprod_{i \in \mathbb{Z}} \langle c_i \rangle) * \langle b
\rangle$ of $P_n$. -/
abbrev PrideBaseGroup (n : ℕ) : Type :=
  Monoid.CoprodI (PrideFactor n)

/-- The generator $b$ of `PrideBaseGroup n`. -/
@[expose] def prideB (n : ℕ) : PrideBaseGroup n :=
  Monoid.CoprodI.of (i := none) (Multiplicative.ofAdd (1 : ℤ))

/-- The $i$-th generator $c_i$ ($i \in \mathbb{Z}$) of `PrideBaseGroup n`. -/
@[expose] def prideC (n : ℕ) (i : ℤ) : PrideBaseGroup n :=
  Monoid.CoprodI.of (i := some i) (Multiplicative.ofAdd (1 : ZMod n))

@[simp] theorem prideC_pow_n (n : ℕ) (i : ℤ) : prideC n i ^ n = 1 := by
  rw [prideC, ← map_pow]
  have h1 : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  rw [h1, map_one]

private def zpowHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun k := g ^ Multiplicative.toAdd k
  map_one' := zpow_zero g
  map_mul' a b := zpow_add g (Multiplicative.toAdd a) (Multiplicative.toAdd b)

private def zmodPowHom {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  (ZMod.lift n ⟨
    { toFun := fun k ↦ Additive.ofMul (g ^ k)
      map_zero' := zpow_zero g
      map_add' := fun a b ↦ zpow_add g a b },
    by
      change Additive.ofMul (g ^ (n : ℤ)) = Additive.ofMul 1
      rw [zpow_natCast, hg]⟩).toMultiplicative

private lemma zmodPowHom_ofAdd_one {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    zmodPowHom n g hg (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := Int.cast_one.symm
  rw [h1]
  change Additive.toMul ((ZMod.lift n _) ((1 : ℤ) : ZMod n)) = g
  rw [ZMod.lift_coe]
  exact zpow_one g

private def prideBaseLift {n : ℕ} {G : Type*} [Group G] (gb : G) (gc : ℤ → G)
    (hgc : ∀ i, gc i ^ n = 1) : PrideBaseGroup n →* G :=
  Monoid.CoprodI.lift fun idx ↦
    match idx with
    | none => zpowHom gb
    | some i => zmodPowHom n (gc i) (hgc i)

@[simp] private lemma prideBaseLift_prideB {n : ℕ} {G : Type*} [Group G] (gb : G) (gc : ℤ → G)
    (hgc : ∀ i, gc i ^ n = 1) : prideBaseLift gb gc hgc (prideB n) = gb := by
  simp [prideBaseLift, prideB, zpowHom]

@[simp] private lemma prideBaseLift_prideC {n : ℕ} {G : Type*} [Group G] (gb : G) (gc : ℤ → G)
    (hgc : ∀ i, gc i ^ n = 1) (i : ℤ) : prideBaseLift gb gc hgc (prideC n i) = gc i := by
  simp [prideBaseLift, prideC, zmodPowHom_ofAdd_one]

@[ext] private lemma prideBase_hom_ext {n : ℕ} {G : Type*} [Group G]
    {f g : PrideBaseGroup n →* G}
    (hb : f (prideB n) = g (prideB n)) (hc : ∀ i, f (prideC n i) = g (prideC n i)) : f = g := by
  apply Monoid.CoprodI.ext_hom
  intro idx
  cases idx with
  | none =>
    refine MonoidHom.ext fun x ↦ ?_
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x := by
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
      rfl
    have hb' : f (Monoid.CoprodI.of (i := none) (Multiplicative.ofAdd (1 : ℤ))) =
        g (Monoid.CoprodI.of (i := none) (Multiplicative.ofAdd (1 : ℤ))) := hb
    change f (Monoid.CoprodI.of (i := none) x) = g (Monoid.CoprodI.of (i := none) x)
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [map_zpow (Monoid.CoprodI.of (M := PrideFactor n) (i := none)), map_zpow f, map_zpow g, hb']
  | some i =>
    refine MonoidHom.ext fun x ↦ ?_
    have hc' : f (Monoid.CoprodI.of (i := some i) (Multiplicative.ofAdd (1 : ZMod n))) =
        g (Monoid.CoprodI.of (i := some i) (Multiplicative.ofAdd (1 : ZMod n))) := hc i
    change f (Monoid.CoprodI.of (i := some i) x) = g (Monoid.CoprodI.of (i := some i) x)
    by_cases hn : n = 0
    · subst hn
      have hx : x = (Multiplicative.ofAdd (1 : ZMod 0)) ^ (Multiplicative.toAdd x : ℤ) := by
        rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
        rfl
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_zpow (Monoid.CoprodI.of (M := PrideFactor 0) (i := some i)), map_zpow f, map_zpow g,
        hc']
    · have : NeZero n := ⟨hn⟩
      have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_pow (Monoid.CoprodI.of (i := some i)), map_pow f, map_pow g, hc']

private def prideShiftHom (n : ℕ) : PrideBaseGroup n →* PrideBaseGroup n :=
  prideBaseLift (prideC n 0 * prideB n) (fun i ↦ prideC n (i + 1)) (fun i ↦ prideC_pow_n n (i + 1))

private def prideShiftInvHom (n : ℕ) : PrideBaseGroup n →* PrideBaseGroup n :=
  prideBaseLift ((prideC n (-1))⁻¹ * prideB n) (fun i ↦ prideC n (i - 1))
    (fun i ↦ prideC_pow_n n (i - 1))

/-- The shift automorphism $\varphi \in \mathrm{Aut}(A_n)$ sending $c_i \mapsto c_{i+1}$ and
$b \mapsto c_0 b$. -/
def prideShiftAut (n : ℕ) : PrideBaseGroup n ≃* PrideBaseGroup n where
  toFun := prideShiftHom n
  invFun := prideShiftInvHom n
  left_inv x := by
    have h : (prideShiftInvHom n).comp (prideShiftHom n) = MonoidHom.id _ := by
      apply prideBase_hom_ext
      · simp [prideShiftHom, prideShiftInvHom]
      · intro i
        simp [prideShiftHom, prideShiftInvHom]
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : (prideShiftHom n).comp (prideShiftInvHom n) = MonoidHom.id _ := by
      apply prideBase_hom_ext
      · simp [prideShiftHom, prideShiftInvHom]
      · intro i
        simp [prideShiftHom, prideShiftInvHom]
    exact DFunLike.congr_fun h x
  map_mul' := (prideShiftHom n).map_mul

@[simp] theorem prideShiftAut_prideB (n : ℕ) :
    prideShiftAut n (prideB n) = prideC n 0 * prideB n := by
  simp [prideShiftAut, prideShiftHom]

@[simp] theorem prideShiftAut_prideC (n : ℕ) (i : ℤ) :
    prideShiftAut n (prideC n i) = prideC n (i + 1) := by
  simp [prideShiftAut, prideShiftHom]

@[simp] theorem prideShiftAut_symm_prideB (n : ℕ) :
    (prideShiftAut n).symm (prideB n) = (prideC n (-1))⁻¹ * prideB n := by
  simp [prideShiftAut, prideShiftInvHom]

@[simp] theorem prideShiftAut_symm_prideC (n : ℕ) (i : ℤ) :
    (prideShiftAut n).symm (prideC n i) = prideC n (i - 1) := by
  simp [prideShiftAut, prideShiftInvHom]

/-- The action homomorphism $\langle a \rangle \to \mathrm{Aut}(A_n)$ sending
$\mathrm{ofAdd}(k) \mapsto \varphi^k$. -/
@[expose] def prideAction (n : ℕ) : Multiplicative ℤ →* MulAut (PrideBaseGroup n) where
  toFun k := prideShiftAut n ^ Multiplicative.toAdd k
  map_one' := zpow_zero (prideShiftAut n)
  map_mul' a b := zpow_add (prideShiftAut n) (Multiplicative.toAdd a) (Multiplicative.toAdd b)

@[simp] theorem prideAction_ofAdd (n : ℕ) (k : ℤ) :
    prideAction n (Multiplicative.ofAdd k) = prideShiftAut n ^ k :=
  rfl

private lemma prideSemidirect_conj_c_zpow (n : ℕ) (i : ℤ) :
    SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd i) *
      SemidirectProduct.inl (prideC n 0) *
      (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd i))⁻¹ =
    SemidirectProduct.inl (prideC n i) := by
  have hstep : ∀ k : ℤ,
      SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) *
        SemidirectProduct.inl (prideC n k) *
        (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ =
      SemidirectProduct.inl (prideC n (k + 1)) := by
    intro k
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    simp
  have hstep_inv : ∀ k : ℤ,
      (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
        SemidirectProduct.inl (prideC n k) *
        SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) =
      SemidirectProduct.inl (prideC n (k - 1)) := by
    intro k
    rw [← map_inv, ← SemidirectProduct.inl_aut_inv]
    simp
  induction i using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : (Multiplicative.ofAdd ((k : ℤ) + 1) : Multiplicative ℤ) =
        Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (k : ℤ) := by
      rw [← ofAdd_add, add_comm]
    rw [h1, map_mul, mul_inv_rev]
    calc _ = SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) *
            (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (k : ℤ)) *
              SemidirectProduct.inl (prideC n 0) *
              (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (k : ℤ)))⁻¹) *
            (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ := by
          simp [mul_assoc]
      _ = SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) *
            SemidirectProduct.inl (prideC n k) *
            (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ := by
          rw [ih]
      _ = SemidirectProduct.inl (prideC n ((k : ℤ) + 1)) := hstep k
  | pred k ih =>
    have h1 : (Multiplicative.ofAdd (-(k : ℤ) - 1) : Multiplicative ℤ) =
        (Multiplicative.ofAdd (1 : ℤ))⁻¹ * Multiplicative.ofAdd (-(k : ℤ)) := by
      rw [← ofAdd_neg, ← ofAdd_add, sub_eq_neg_add]
    rw [h1, map_mul, mul_inv_rev]
    calc _ = (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
            (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (-(k : ℤ))) *
              SemidirectProduct.inl (prideC n 0) *
              (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (-(k : ℤ))))⁻¹) *
            SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) := by
          simp [mul_assoc]
      _ = (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
            SemidirectProduct.inl (prideC n (-(k : ℤ))) *
            SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) := by
          rw [ih]
      _ = SemidirectProduct.inl (prideC n (-(k : ℤ) - 1)) := hstep_inv (-(k : ℤ))

private def toPrideGroupHom (n : ℕ) :
    (PrideBaseGroup n ⋊[prideAction n] Multiplicative ℤ) →* PrideGroup n :=
  let fn : PrideBaseGroup n →* PrideGroup n :=
    prideBaseLift (PrideGroup.b n)
      (fun i ↦ PrideGroup.a n ^ i * PrideGroup.c n * (PrideGroup.a n) ^ (-i))
      (fun i ↦ by
        rw [zpow_neg, conj_pow, PrideGroup.c_pow, mul_one, mul_inv_cancel])
  let fg : Multiplicative ℤ →* PrideGroup n := zpowHom (PrideGroup.a n)
  have h1 : fn.comp (prideShiftAut n).toMonoidHom =
      (MulAut.conj (PrideGroup.a n)).toMonoidHom.comp fn := by
    apply prideBase_hom_ext
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, prideShiftAut_prideB,
        map_mul, fn, prideBaseLift_prideC, prideBaseLift_prideB, zpow_zero, neg_zero, one_mul,
        mul_one, MulAut.conj_apply]
      have hcomm : PrideGroup.a n * PrideGroup.b n * (PrideGroup.a n)⁻¹ * (PrideGroup.b n)⁻¹ =
          PrideGroup.c n := PrideGroup.commutator_a_b n
      calc PrideGroup.c n * PrideGroup.b n
          = (PrideGroup.a n * PrideGroup.b n * (PrideGroup.a n)⁻¹ * (PrideGroup.b n)⁻¹) *
              PrideGroup.b n := by rw [hcomm]
        _ = PrideGroup.a n * PrideGroup.b n * (PrideGroup.a n)⁻¹ := by simp [mul_assoc]
    · intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, prideShiftAut_prideC,
        fn, prideBaseLift_prideC, MulAut.conj_apply]
      have hi1 : PrideGroup.a n ^ (i + 1) = PrideGroup.a n * PrideGroup.a n ^ i := by
        rw [add_comm, zpow_one_add]
      have hi2 : (PrideGroup.a n) ^ (-(i + 1)) = (PrideGroup.a n) ^ (-i) * (PrideGroup.a n)⁻¹ := by
        rw [neg_add, zpow_add, zpow_neg_one]
      rw [hi1, hi2]
      simp [mul_assoc]
  have hinv : fn.comp (prideShiftAut n).symm.toMonoidHom =
      (MulAut.conj (PrideGroup.a n)⁻¹).toMonoidHom.comp fn := by
    refine MonoidHom.ext fun u ↦ ?_
    have hu := DFunLike.congr_fun h1 ((prideShiftAut n).symm u)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      MulAut.conj_apply] at hu ⊢
    calc fn ((prideShiftAut n).symm u)
        = (PrideGroup.a n)⁻¹ * (PrideGroup.a n * fn ((prideShiftAut n).symm u) *
            (PrideGroup.a n)⁻¹) * PrideGroup.a n := by simp [mul_assoc]
      _ = (PrideGroup.a n)⁻¹ * fn u * (PrideGroup.a n)⁻¹⁻¹ := by rw [← hu, inv_inv]
  SemidirectProduct.lift fn fg fun g ↦ by
    set k := Multiplicative.toAdd g
    have hg : g = Multiplicative.ofAdd k := (ofAdd_toAdd g).symm
    rw [hg, prideAction_ofAdd]
    change fn.comp ((prideShiftAut n) ^ k).toMonoidHom =
      (MulAut.conj (PrideGroup.a n ^ k)).toMonoidHom.comp fn
    induction k using Int.induction_on with
    | zero =>
      refine MonoidHom.ext fun u ↦ ?_
      simp
    | succ k ih =>
      refine MonoidHom.ext fun u ↦ ?_
      have hsucc : (prideShiftAut n) ^ ((k : ℤ) + 1) =
          prideShiftAut n * (prideShiftAut n) ^ (k : ℤ) := by
        rw [add_comm, zpow_one_add]
      have hpow : PrideGroup.a n ^ ((k : ℤ) + 1) = PrideGroup.a n * PrideGroup.a n ^ (k : ℤ) := by
        rw [add_comm, zpow_one_add]
      simp only [hsucc, hpow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply,
        MulAut.conj_apply]
      have h1u := DFunLike.congr_fun h1 ((prideShiftAut n ^ (k : ℤ)) u)
      have ihu := DFunLike.congr_fun ih u
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1u ihu
      rw [h1u, ihu]
      simp [mul_assoc]
    | pred k ih =>
      refine MonoidHom.ext fun u ↦ ?_
      have hpred : (prideShiftAut n) ^ (-(k : ℤ) - 1) =
          (prideShiftAut n)⁻¹ * (prideShiftAut n) ^ (-(k : ℤ)) := by
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
      have hpow : PrideGroup.a n ^ (-(k : ℤ) - 1) =
          (PrideGroup.a n)⁻¹ * PrideGroup.a n ^ (-(k : ℤ)) := by
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
      simp only [hpred, hpow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply,
        MulAut.inv_apply, MulAut.conj_apply]
      have hinvu := DFunLike.congr_fun hinv ((prideShiftAut n ^ (-(k : ℤ))) u)
      have ihu := DFunLike.congr_fun ih u
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hinvu ihu
      rw [hinvu, ihu]
      simp [mul_assoc]

private def ofPrideGroupHom (n : ℕ) :
    PrideGroup n →* (PrideBaseGroup n ⋊[prideAction n] Multiplicative ℤ) :=
  PrideGroup.lift
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
    (SemidirectProduct.inl (prideB n))
    (SemidirectProduct.inl (prideC n 0))
    (by
      rw [commutatorElement_def]
      have hab : SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) *
          SemidirectProduct.inl (prideB n) *
          (SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ =
        SemidirectProduct.inl (prideC n 0 * prideB n) := by
        rw [← map_inv, ← SemidirectProduct.inl_aut]
        simp
      rw [hab, map_mul, mul_assoc, mul_inv_cancel, mul_one])
    (by rw [← map_pow, prideC_pow_n, map_one])

/-- The semidirect product isomorphism
$A_n \rtimes \langle a \rangle \simeq^* P_n$ sending $(1, \mathrm{ofAdd}(1)) \mapsto a$,
$(b, 1) \mapsto b$, and $(c_i, 1) \mapsto a^i c a^{-i}$. -/
def prideSemidirectEquiv (n : ℕ) :
    (PrideBaseGroup n ⋊[prideAction n] Multiplicative ℤ) ≃* PrideGroup n where
  toFun := toPrideGroupHom n
  invFun := ofPrideGroupHom n
  left_inv x := by
    have hcomp : (ofPrideGroupHom n).comp (toPrideGroupHom n) = MonoidHom.id _ := by
      refine MonoidHom.ext fun u ↦ ?_
      rw [← SemidirectProduct.inl_left_mul_inr_right u, map_mul, map_mul, MonoidHom.id_apply]
      congr 1
      · have hinl : ((ofPrideGroupHom n).comp (toPrideGroupHom n)).comp SemidirectProduct.inl =
            SemidirectProduct.inl := by
          apply prideBase_hom_ext
          · simp only [MonoidHom.comp_apply, toPrideGroupHom, SemidirectProduct.lift_inl,
              prideBaseLift_prideB, ofPrideGroupHom, PrideGroup.lift_b]
          · intro i
            simp only [MonoidHom.comp_apply, toPrideGroupHom, SemidirectProduct.lift_inl,
              prideBaseLift_prideC, map_mul, map_zpow, ofPrideGroupHom, PrideGroup.lift_a,
              PrideGroup.lift_c]
            have hinr_i :
                SemidirectProduct.inr (φ := prideAction n) (Multiplicative.ofAdd (1 : ℤ)) ^ i =
                  SemidirectProduct.inr (Multiplicative.ofAdd i) := by
              rw [← map_zpow, ← ofAdd_zsmul]
              simp
            rw [zpow_neg, hinr_i]
            exact prideSemidirect_conj_c_zpow n i
        exact DFunLike.congr_fun hinl u.left
      · set k := Multiplicative.toAdd u.right
        have hu_right : u.right = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
          rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
          rfl
        simp [toPrideGroupHom, ofPrideGroupHom, zpowHom, hu_right]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp : (toPrideGroupHom n).comp (ofPrideGroupHom n) = MonoidHom.id _ := by
      apply PrideGroup.hom_ext
      · simp [toPrideGroupHom, ofPrideGroupHom, zpowHom]
      · simp [toPrideGroupHom, ofPrideGroupHom]
      · simp [toPrideGroupHom, ofPrideGroupHom]
    exact DFunLike.congr_fun hcomp x
  map_mul' := (toPrideGroupHom n).map_mul

@[simp] theorem prideSemidirectEquiv_inr_one (n : ℕ) :
    prideSemidirectEquiv n (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) =
      PrideGroup.a n := by
  simp [prideSemidirectEquiv, toPrideGroupHom, zpowHom]

@[simp] theorem prideSemidirectEquiv_inl_prideB (n : ℕ) :
    prideSemidirectEquiv n (SemidirectProduct.inl (prideB n)) = PrideGroup.b n := by
  simp [prideSemidirectEquiv, toPrideGroupHom]

@[simp] theorem prideSemidirectEquiv_inl_prideC (n : ℕ) (i : ℤ) :
    prideSemidirectEquiv n (SemidirectProduct.inl (prideC n i)) =
      PrideGroup.a n ^ i * PrideGroup.c n * (PrideGroup.a n) ^ (-i) := by
  simp [prideSemidirectEquiv, toPrideGroupHom]

/-! ### Torsion Classification in $P_n$ and Proposition `Pride groups quasi-Burnside` -/

/-- Abelianization homomorphism $\sigma : A_n \to \langle \beta \rangle \times \langle \gamma
\rangle \cong \mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ sending $b \mapsto (\beta, 1)$ and
$c_i \mapsto (1, \gamma)$ for all $i \in \mathbb{Z}$. -/
def prideBaseAbHom (n : ℕ) :
    PrideBaseGroup n →* Multiplicative ℤ × Multiplicative (ZMod n) :=
  prideBaseLift (Multiplicative.ofAdd (1 : ℤ), 1) (fun _ ↦ (1, Multiplicative.ofAdd (1 : ZMod n)))
    (fun _ ↦ Prod.ext (by simp) (by
      change (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]))

@[simp] theorem prideBaseAbHom_prideB (n : ℕ) :
    prideBaseAbHom n (prideB n) = (Multiplicative.ofAdd (1 : ℤ), 1) := by
  simp [prideBaseAbHom]

@[simp] theorem prideBaseAbHom_prideC (n : ℕ) (i : ℤ) :
    prideBaseAbHom n (prideC n i) = (1, Multiplicative.ofAdd (1 : ZMod n)) := by
  simp [prideBaseAbHom]

private lemma isOfFinOrder_map {G H : Type*} [Group G] [Group H] (f : G →* H) {x : G}
    (hx : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
  obtain ⟨n, hn, hpow⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩

private lemma isOfFinOrder_of_isConj {G : Type*} [Group G] {x y : G}
    (hx : IsOfFinOrder x) (hxy : IsConj x y) : IsOfFinOrder y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
  rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
  obtain ⟨n, hn, hpow⟩ := hx
  exact ⟨n, hn, by rw [conj_pow, hpow, mul_one, mul_inv_cancel]⟩

private lemma isConj_zpow {G : Type*} [Group G] {x y : G} (hxy : IsConj x y) (r : ℤ) :
    IsConj (x ^ r) (y ^ r) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
  exact isConj_iff.mpr ⟨c, conj_zpow.symm⟩

private lemma isConj_prideC_pow_of_isOfFinOrder_base {n : ℕ} {u : PrideBaseGroup n}
    (hu : IsOfFinOrder u) :
    ∃ (i : ℤ) (s : ℕ), IsConj u (prideC n i ^ s) := by
  obtain ⟨idx, x, hconj⟩ := CoprodI.isConj_of_of_isOfFinOrder hu
  cases idx with
  | none =>
    have hx_fin : IsOfFinOrder (Monoid.CoprodI.of (i := none) x : PrideBaseGroup n) :=
      isOfFinOrder_of_isConj hu hconj
    obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx_fin
    rw [← map_pow] at hm_pow
    have hxm : x ^ m = 1 :=
      Monoid.CoprodI.of_injective none (hm_pow.trans (map_one _).symm)
    have hadd : m • Multiplicative.toAdd x = 0 := by
      have := congrArg Multiplicative.toAdd hxm
      simpa using this
    have hx1 : x = 1 := by
      have h0 : Multiplicative.toAdd x = 0 := by
        rcases smul_eq_zero.mp hadd with hm0 | h0
        · omega
        · exact h0
      exact Multiplicative.toAdd.injective (by simpa using h0)
    have hof1 : (Monoid.CoprodI.of (i := none) x : PrideBaseGroup n) = 1 := by
      rw [hx1, map_one]
    exact ⟨0, 0, by simpa [hof1] using hconj⟩
  | some i =>
    by_cases hn : n = 0
    · subst hn
      have hx_fin : IsOfFinOrder (Monoid.CoprodI.of (i := some i) x : PrideBaseGroup 0) :=
        isOfFinOrder_of_isConj hu hconj
      obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx_fin
      rw [← map_pow] at hm_pow
      have hxm : x ^ m = 1 :=
        Monoid.CoprodI.of_injective (some i) (hm_pow.trans (map_one _).symm)
      have hx1 : x = 1 := by
        have h0 : m = 0 ∨ x = 1 := by
          simpa using congrArg Multiplicative.toAdd hxm
        rcases h0 with hm0 | hx1
        · omega
        · exact hx1
      have hof1 : (Monoid.CoprodI.of (i := some i) x : PrideBaseGroup 0) = 1 := by
        rw [hx1, map_one]
      exact ⟨i, 0, by simpa [hof1] using hconj⟩
    · have : NeZero n := ⟨hn⟩
      refine ⟨i, (Multiplicative.toAdd x).val, ?_⟩
      have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      have hof : (Monoid.CoprodI.of (i := some i) x : PrideBaseGroup n) =
          prideC n i ^ (Multiplicative.toAdd x).val := by
        conv_lhs => rw [hx]
        rw [map_pow, prideC]
      rwa [hof] at hconj

private lemma isOfFinOrder_base_of_isOfFinOrder_semidirect {n : ℕ}
    {g : PrideBaseGroup n ⋊[prideAction n] Multiplicative ℤ} (hg : IsOfFinOrder g) :
    g.right = 1 ∧ IsOfFinOrder g.left := by
  have hright_fin : IsOfFinOrder (SemidirectProduct.rightHom g) :=
    isOfFinOrder_map SemidirectProduct.rightHom hg
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hright_fin
  have hadd : m • Multiplicative.toAdd g.right = 0 := by
    have := congrArg Multiplicative.toAdd hm_pow
    simpa [SemidirectProduct.rightHom_eq_right] using this
  have hright1 : g.right = 1 := by
    have h0 : Multiplicative.toAdd g.right = 0 := by
      rcases smul_eq_zero.mp hadd with hm0 | h0
      · omega
      · exact h0
    exact Multiplicative.toAdd.injective (by simpa using h0)
  have hg_inl : SemidirectProduct.inl g.left = g := by
    have := SemidirectProduct.inl_left_mul_inr_right g
    rwa [hright1, map_one, mul_one] at this
  have hleft_fin : IsOfFinOrder g.left := by
    rw [isOfFinOrder_iff_pow_eq_one] at hg ⊢
    obtain ⟨k, hk_pos, hk_pow⟩ := hg
    refine ⟨k, hk_pos, SemidirectProduct.inl_injective (φ := prideAction n) ?_⟩
    rw [map_pow, hg_inl, hk_pow, map_one]
  exact ⟨hright1, hleft_fin⟩

/-- Every finite-order element in Pride's group $P_n$ is conjugate to a power `c ^ s` of `c`. -/
theorem PrideGroup.isConj_c_pow_of_isOfFinOrder (n : ℕ) {x : PrideGroup n}
    (hx : IsOfFinOrder x) : ∃ s : ℕ, IsConj x (PrideGroup.c n ^ s) := by
  let e := prideSemidirectEquiv n
  have hx0 : IsOfFinOrder (e.symm x) := isOfFinOrder_map e.symm.toMonoidHom hx
  obtain ⟨hright1, hleft_fin⟩ := isOfFinOrder_base_of_isOfFinOrder_semidirect hx0
  obtain ⟨i, s, hconj_base⟩ := isConj_prideC_pow_of_isOfFinOrder_base hleft_fin
  have hconj_sd : IsConj (e.symm x) (SemidirectProduct.inl (prideC n i ^ s)) := by
    have hg_inl : SemidirectProduct.inl (φ := prideAction n) (e.symm x).left = e.symm x := by
      have := SemidirectProduct.inl_left_mul_inr_right (e.symm x)
      rwa [hright1, map_one, mul_one] at this
    rw [← hg_inl]
    exact SemidirectProduct.inl.map_isConj hconj_base
  have hconj_p : IsConj x (e (SemidirectProduct.inl (prideC n i ^ s))) := by
    have := e.toMonoidHom.map_isConj hconj_sd
    simpa [MulEquiv.apply_symm_apply] using this
  have he_pow : e (SemidirectProduct.inl (prideC n i ^ s)) =
      PrideGroup.a n ^ i * (PrideGroup.c n ^ s) * (PrideGroup.a n) ^ (-i) := by
    rw [map_pow, map_pow, prideSemidirectEquiv_inl_prideC, zpow_neg, conj_pow]
  have hconj_c : IsConj (PrideGroup.a n ^ i * (PrideGroup.c n ^ s) * (PrideGroup.a n) ^ (-i))
      (PrideGroup.c n ^ s) :=
    isConj_iff.mpr ⟨(PrideGroup.a n) ^ (-i), by simp [mul_assoc]⟩
  exact ⟨s, hconj_p.trans (he_pow ▸ hconj_c)⟩

private lemma prideGroup_finOrder_mul_pow_eq (n : ℕ) {x y z : PrideGroup n}
    (hxyz : x * y = z) (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z) :
    ∃ s t u : ℕ, IsConj x (PrideGroup.c n ^ s) ∧ IsConj y (PrideGroup.c n ^ t) ∧
      IsConj z (PrideGroup.c n ^ u) ∧ ∀ r : ℤ,
        (PrideGroup.c n ^ s) ^ r * (PrideGroup.c n ^ t) ^ r = (PrideGroup.c n ^ u) ^ r := by
  let e := prideSemidirectEquiv n
  have hx0 : IsOfFinOrder (e.symm x) := isOfFinOrder_map e.symm.toMonoidHom hx
  have hy0 : IsOfFinOrder (e.symm y) := isOfFinOrder_map e.symm.toMonoidHom hy
  have hz0 : IsOfFinOrder (e.symm z) := isOfFinOrder_map e.symm.toMonoidHom hz
  obtain ⟨hxr, hxl⟩ := isOfFinOrder_base_of_isOfFinOrder_semidirect hx0
  obtain ⟨hyr, hyl⟩ := isOfFinOrder_base_of_isOfFinOrder_semidirect hy0
  obtain ⟨hzr, hzl⟩ := isOfFinOrder_base_of_isOfFinOrder_semidirect hz0
  obtain ⟨h, s, hcs⟩ := isConj_prideC_pow_of_isOfFinOrder_base hxl
  obtain ⟨i, t, hct⟩ := isConj_prideC_pow_of_isOfFinOrder_base hyl
  obtain ⟨j, u, hcu⟩ := isConj_prideC_pow_of_isOfFinOrder_base hzl
  have hmul_sd : e.symm x * e.symm y = e.symm z := by
    rw [← map_mul, hxyz]
  have hmul_left : (e.symm x).left * (e.symm y).left = (e.symm z).left := by
    have := congrArg SemidirectProduct.left hmul_sd
    simpa [hxr] using this
  have hab_mul : prideBaseAbHom n (e.symm x).left * prideBaseAbHom n (e.symm y).left =
      prideBaseAbHom n (e.symm z).left := by
    rw [← map_mul, hmul_left]
  have hab_x : prideBaseAbHom n (e.symm x).left = (1, Multiplicative.ofAdd (s : ZMod n)) := by
    obtain ⟨c₁, hc₁⟩ := isConj_iff.mp ((prideBaseAbHom n).map_isConj hcs)
    have hcs_eq : prideBaseAbHom n (e.symm x).left = prideBaseAbHom n (prideC n h ^ s) := by
      simpa using hc₁
    rw [hcs_eq, map_pow, prideBaseAbHom_prideC]
    ext
    · simp
    · simp [← ofAdd_nsmul]
  have hab_y : prideBaseAbHom n (e.symm y).left = (1, Multiplicative.ofAdd (t : ZMod n)) := by
    obtain ⟨c₂, hc₂⟩ := isConj_iff.mp ((prideBaseAbHom n).map_isConj hct)
    have hct_eq : prideBaseAbHom n (e.symm y).left = prideBaseAbHom n (prideC n i ^ t) := by
      simpa using hc₂
    rw [hct_eq, map_pow, prideBaseAbHom_prideC]
    ext
    · simp
    · simp [← ofAdd_nsmul]
  have hab_z : prideBaseAbHom n (e.symm z).left = (1, Multiplicative.ofAdd (u : ZMod n)) := by
    obtain ⟨c₃, hc₃⟩ := isConj_iff.mp ((prideBaseAbHom n).map_isConj hcu)
    have hcu_eq : prideBaseAbHom n (e.symm z).left = prideBaseAbHom n (prideC n j ^ u) := by
      simpa using hc₃
    rw [hcu_eq, map_pow, prideBaseAbHom_prideC]
    ext
    · simp
    · simp [← ofAdd_nsmul]
  rw [hab_x, hab_y, hab_z] at hab_mul
  have hmod_zmod : ((s + t : ℕ) : ZMod n) = (u : ZMod n) := by
    have := congrArg (fun p ↦ Multiplicative.toAdd p.2) hab_mul
    simpa [Nat.cast_add] using this
  have hpow_c : ∀ r : ℤ,
      (PrideGroup.c n ^ s) ^ r * (PrideGroup.c n ^ t) ^ r = (PrideGroup.c n ^ u) ^ r := by
    intro r
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (u : ℤ) ((s + t : ℕ) : ℤ) n).mp
      (by simpa using hmod_zmod.symm)
    have hrel : (s : ℤ) * r + (t : ℤ) * r = (u : ℤ) * r + (n : ℤ) * (k * r) := by
      calc (s : ℤ) * r + (t : ℤ) * r
          = (((s + t : ℕ) : ℤ) - (u : ℤ)) * r + (u : ℤ) * r := by push_cast; ring
        _ = ((n : ℤ) * k) * r + (u : ℤ) * r := by rw [hk]
        _ = (u : ℤ) * r + (n : ℤ) * (k * r) := by ring
    have hnc : PrideGroup.c n ^ ((n : ℤ) * (k * r)) = 1 := by
      rw [zpow_mul, zpow_natCast, PrideGroup.c_pow, one_zpow]
    rw [hrel, zpow_add, hnc, mul_one]
  have push_conj : ∀ {w : PrideGroup n} {idx : ℤ} {k : ℕ},
      (e.symm w).right = 1 → IsConj (e.symm w).left (prideC n idx ^ k) →
      IsConj w (PrideGroup.c n ^ k) := by
    intro w idx k hwr hcw
    have hw_inl : SemidirectProduct.inl (φ := prideAction n) (e.symm w).left = e.symm w := by
      have := SemidirectProduct.inl_left_mul_inr_right (e.symm w)
      rwa [hwr, map_one, mul_one] at this
    have h1 : IsConj w (e (SemidirectProduct.inl (prideC n idx ^ k))) := by
      have := e.toMonoidHom.map_isConj (hw_inl ▸ SemidirectProduct.inl.map_isConj hcw)
      simpa [MulEquiv.apply_symm_apply] using this
    have h2 : e (SemidirectProduct.inl (prideC n idx ^ k)) =
        PrideGroup.a n ^ idx * (PrideGroup.c n ^ k) * (PrideGroup.a n) ^ (-idx) := by
      rw [map_pow, map_pow, prideSemidirectEquiv_inl_prideC, zpow_neg, conj_pow]
    have h3 : IsConj (PrideGroup.a n ^ idx * (PrideGroup.c n ^ k) * (PrideGroup.a n) ^ (-idx))
        (PrideGroup.c n ^ k) :=
      isConj_iff.mpr ⟨(PrideGroup.a n) ^ (-idx), by simp [mul_assoc]⟩
    exact h1.trans (h2 ▸ h3)
  exact ⟨s, t, u, push_conj hxr hcs, push_conj hyr hct, push_conj hzr hcu, hpow_c⟩

/-- Proposition (`Proposition: Pride groups quasi-Burnside`): for every integer $n \geq 2$,
Pride's group $P_n = \langle a, b, c \mid [a, b] = c, \, c^n = 1 \rangle$ is quasi-Burnside. -/
theorem isQuasiBurnside_prideGroup (n : ℕ) (_hn : 2 ≤ n) : IsQuasiBurnside (PrideGroup n) := by
  intro r x y z hxyz hx hy hz
  by_cases hord : orderOf x = 0 ∨ orderOf y = 0 ∨ orderOf z = 0
  · exact exists_mul_eq_isConj_of_orderOf_eq_zero hord hxyz hx hy hz
  · push Not at hord
    rcases hord with ⟨hox, hoy, hoz⟩
    obtain ⟨s, t, u, hcs, hct, hcu, hpow_c⟩ := prideGroup_finOrder_mul_pow_eq n hxyz
      (orderOf_pos_iff.mp (Nat.pos_of_ne_zero hox))
      (orderOf_pos_iff.mp (Nat.pos_of_ne_zero hoy))
      (orderOf_pos_iff.mp (Nat.pos_of_ne_zero hoz))
    exact ⟨(PrideGroup.c n ^ s) ^ r, (PrideGroup.c n ^ t) ^ r, (PrideGroup.c n ^ u) ^ r,
      hpow_c r, isConj_zpow hcs.symm r, isConj_zpow hct.symm r, isConj_zpow hcu.symm r⟩

/-- Proposition (`Proposition: Pride groups quasi-Burnside`): for every integer $n \geq 2$,
Pride's group $P_n = \langle a, b, c \mid [a, b] = c, \, c^n = 1 \rangle$ is quasi-Honda. -/
theorem isQuasiHonda_prideGroup (n : ℕ) (hn : 2 ≤ n) : IsQuasiHonda (PrideGroup n) :=
  (isQuasiBurnside_prideGroup n hn).isQuasiHonda

end Papers.arxiv_2505_06130
