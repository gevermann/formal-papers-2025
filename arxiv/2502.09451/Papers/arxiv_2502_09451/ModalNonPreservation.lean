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

public import PaperLib.Logic.Modal.UltrafilterExtension
public import Papers.arxiv_2502_09451.BoundedStructures

import PaperLib.ModelTheory.Saturation.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Modal Non-Preservation for Almost Bounded Frames (Section 2.5, Example 2.11)

Formalization of Example 2.11 and its two claims from Section 2.5 of Zalán Molnár,
*"Notes on ultrafilter extensions of almost bounded structures"* (`arXiv:2502.09451`):
1. The second-order frame conditions $(\ast)$ (`HasConnectedSucc`) and $(\ast\ast)$ (`HasStarStar`)
   at a node $w \in A$.
2. The modal formulas $\mathsf{Alt}_n$ (`altFormula`) and $\varphi$ (`nonFOFormula`), with disjoint
   propositional variable sets.
3. Local frame correspondence of $\mathsf{Alt}_n$ with out-degree $\le n$
   (`altFormula_local_correspondence`) and of $\varphi$ with $(\ast\ast)$
   (`claim_phi_local_correspondence`, Example 2.11, Claim 1).
4. Failure of modal preservation under ultrafilter extensions for almost bounded frames
   (`claim_alt_or_phi_not_preserved`, Example 2.11, Claim 2), a concrete almost bounded
   witness frame on $\mathbb{N}$ (`exists_concrete_almostBounded_modal_nonpreservation`), and
   formal counterexamples to both unguarded halves of Claim 2 as printed in `main.tex:799-807`
   (`claim_alt_or_phi_ue_counterexample_without_disjoint`,
   `not_claim_alt_or_phi_ue_without_disjoint`,
   `claim_alt_or_phi_base_counterexample_infOutDegree_only`,
   `not_claim_alt_or_phi_base_of_infOutDegree_only`).

## Formalization Notes

1. Example 2.11, Claim 1 (`main.tex:766-768`): the $(\Rightarrow)$ direction fails; local validity
   of $\varphi$ at $w$ corresponds to `HasPhiCorrespondent R w` (`phi_local_correspondence_iff`) and
   does not imply $(\ast\ast)$ (`claim_phi_converse_counterexample`,
   `not_forall_local_phi_imp_hasStarStar`).
2. Example 2.11, Claim 2 (`main.tex:799-807`): `main.tex:799` assumes $(\ast\ast)$ only at nodes of
   infinite out-degree and omits `Disjoint (R.succ w) (R.pred {w})`. Without $(\ast\ast)$ at
   infinite-in-degree nodes of `infDegreeNodes R`, $\mathcal{A} \Vdash \mathsf{Alt}_n \lor \varphi$
   fails (`claim_alt_or_phi_base_counterexample_infOutDegree_only`); without
   `Disjoint (R.succ w) (R.pred {w})`, $\mathcal{A}^{\mathrm{ue}} \not\Vdash \mathsf{Alt}_n \lor
   \varphi$ fails (`claim_alt_or_phi_ue_counterexample_without_disjoint`). Both missing hypotheses
   are made explicit in `claim_alt_or_phi_not_preserved`; see `README.md#formalization-notes`.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u

open Cardinal Filter SetRel

/-! ### Frame Conditions $(\ast)$ and $(\ast\ast)$ and Modal Formulas $\mathsf{Alt}_n$, $\varphi$ -/

section Example211Defs

/-- Frame condition $(\ast)$ at a world $w \in A$ for $R : \mathrm{SetRel}\, A\, A$: any two
successors $u, v \in R[w]$ are connected by a finite directed walk inside $R[w]$. -/
def HasConnectedSucc {A : Type u} (R : SetRel A A) (w : A) : Prop :=
  ∀ u v : A, u ∈ R.succ w → v ∈ R.succ w →
    ∃ (n : ℕ) (f : Fin (n + 1) → A),
      f 0 = u ∧ f (Fin.last n) = v ∧
      (∀ i : Fin (n + 1), f i ∈ R.succ w) ∧
      (∀ i : Fin n, (f i.castSucc, f i.succ) ∈ R)

/-- Frame condition $(\ast\ast)$ at a world $w \in A$ for $R : \mathrm{SetRel}\, A\, A$:
$(\ast)$ holds at $w$, and either $w$ is irreflexive, $|R[w]| \le 1$, or there exists
$v \in R[w] \setminus \{w\}$ with both $R(w, v)$ and $R(v, w)$. -/
def HasStarStar {A : Type u} (R : SetRel A A) (w : A) : Prop :=
  HasConnectedSucc R w ∧
    ((w, w) ∉ R ∨ (R.succ w).Subsingleton ∨
      ∃ v ∈ R.succ w \ {w}, (w, v) ∈ R ∧ (v, w) ∈ R)

/-- Classical material implication $\psi \to \chi$ defined as $\neg \psi \lor \chi$. -/
def modalImp {K : Type u} (ψ χ : ModalFormula K) : ModalFormula K :=
  .or (.neg ψ) χ

@[simp]
theorem satisfies_modalImp {K W : Type*} {R : SetRel W W} {V : K → Set W} {w : W}
    {ψ χ : ModalFormula K} :
    (modalImp ψ χ).Satisfies R V w ↔ (ψ.Satisfies R V w → χ.Satisfies R V w) := by
  simp only [modalImp, ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
  tauto

/-- The $k$-th disjunct $\Box\bigl(\bigwedge_{i=0}^{k-1} p_i \to p_k\bigr)$ of $\mathsf{Alt}_n$. -/
def altDisjunct (k : ℕ) : ModalFormula ℕ :=
  .box (modalImp (ModalFormula.conjList ((List.range k).map .var)) (.var k))

/-- The bounded-alternativity formula
$\mathsf{Alt}_n := \Box p_0 \lor \dots \lor \Box\bigl(\bigwedge_{i=0}^{n-1} p_i \to p_n\bigr)$
over propositional variables $p_0, \dots, p_n$. -/
def altFormula (n : ℕ) : ModalFormula ℕ :=
  ModalFormula.disjList ((List.range (n + 1)).map altDisjunct)

/-- The non-first-order-definable formula
$\varphi := \bigl(p \land \neg q \land \Box(p \land q \to \Box(p \land q)) \land
\Diamond(p \land q)\bigr) \to \Box(p \land q)$
over variables $p = p_{n+1}$ and $q = p_{n+2}$, disjoint from the variables of $\mathsf{Alt}_n$. -/
def nonFOFormula (n : ℕ) : ModalFormula ℕ :=
  let p : ModalFormula ℕ := .var (n + 1)
  let q : ModalFormula ℕ := .var (n + 2)
  modalImp
    (p.and (q.neg.and ((ModalFormula.box (modalImp (p.and q) (ModalFormula.box (p.and q)))).and
      (ModalFormula.dia (p.and q)))))
    (ModalFormula.box (p.and q))

end Example211Defs

/-! ### Local Frame Correspondence for $\mathsf{Alt}_n$ and $\varphi$ -/

section LocalCorrespondence

lemma satisfies_conjList_range_var {W : Type*} {R : SetRel W W} {V : ℕ → Set W} {w : W} {k : ℕ} :
    (ModalFormula.conjList ((List.range k).map .var)).Satisfies R V w ↔
      ∀ i < k, w ∈ V i := by
  rw [ModalFormula.satisfies_conjList]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ModalFormula.satisfies_var]

/-- $\mathsf{Alt}_n$ locally corresponds to having at most $n$ distinct successors. -/
theorem altFormula_local_correspondence {A : Type*} (R : SetRel A A) (w : A) (n : ℕ) :
    (∀ V : ℕ → Set A, (altFormula n).Satisfies R V w) ↔
      ¬ ∃ f : Fin (n + 1) ↪ A, ∀ i : Fin (n + 1), f i ∈ R.succ w := by
  classical
  refine ⟨fun hvalid ⟨f, hf⟩ ↦ ?_, fun hno V ↦ ?_⟩
  · let V : ℕ → Set A := fun i ↦ R.succ w \ {f ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩}
    have hsat := hvalid V
    rw [altFormula, ModalFormula.satisfies_disjList] at hsat
    obtain ⟨ψ, hψ_mem, hψ_sat⟩ := hsat
    simp only [List.mem_map, List.mem_range] at hψ_mem
    obtain ⟨k, hk_lt, rfl⟩ := hψ_mem
    simp only [altDisjunct, ModalFormula.satisfies_box, satisfies_modalImp,
      satisfies_conjList_range_var, ModalFormula.satisfies_var] at hψ_sat
    have hfk_in : f ⟨k, hk_lt⟩ ∈ V k := by
      refine hψ_sat (f ⟨k, hk_lt⟩) (hf ⟨k, hk_lt⟩) fun i hi ↦ ?_
      refine ⟨hf ⟨k, hk_lt⟩, ?_⟩
      simp only [Set.mem_singleton_iff, Nat.mod_eq_of_lt (lt_trans hi hk_lt)]
      intro heq
      have hfinj := f.injective heq
      have : k = i := congrArg Fin.val hfinj
      omega
    simp only [V, Set.mem_sdiff, Set.mem_singleton_iff, Nat.mod_eq_of_lt hk_lt] at hfk_in
    exact hfk_in.2 trivial
  · by_contra hnot
    rw [altFormula, ModalFormula.satisfies_disjList] at hnot
    push Not at hnot
    have hex : ∀ k : Fin (n + 1), ∃ x : A,
        x ∈ R.succ w ∧ (∀ i < k.1, x ∈ V i) ∧ x ∉ V k.1 := by
      intro k
      have hk := hnot (altDisjunct k.1)
        (List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.2, rfl⟩)
      simp only [altDisjunct, ModalFormula.satisfies_box, satisfies_modalImp,
        satisfies_conjList_range_var, ModalFormula.satisfies_var, not_forall] at hk
      obtain ⟨x, hwx, hall, hxnot⟩ := hk
      exact ⟨x, hwx, hall, hxnot⟩
    choose f hf_succ hf_prev hf_not using hex
    refine hno ⟨⟨f, fun i j hij ↦ ?_⟩, hf_succ⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hf_not i (hij ▸ hf_prev j i.1 hlt)
    · exact hf_not j (hij.symm ▸ hf_prev i j.1 hgt)

/-- When $R[w]$ is finite, $\mathsf{Alt}_n$ is locally valid at $w$ iff $|R[w]| \le n$. -/
theorem altFormula_local_correspondence_of_finite {A : Type*} {R : SetRel A A} {w : A}
    (hfin : (R.succ w).Finite) (n : ℕ) :
    (∀ V : ℕ → Set A, (altFormula n).Satisfies R V w) ↔ (R.succ w).ncard ≤ n := by
  rw [altFormula_local_correspondence]
  refine ⟨fun hno ↦ ?_, fun hcard ⟨f, hf⟩ ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hcard_eq := Set.ncard_eq_toFinset_card (R.succ w) hfin
    let e := hfin.toFinset.equivFin
    refine hno ⟨⟨fun i ↦ (e.symm ⟨i.1, by omega⟩).1, fun i j hij ↦ ?_⟩,
      fun i ↦ hfin.mem_toFinset.mp (e.symm ⟨i.1, by omega⟩).2⟩
    have h1 : e.symm ⟨i.1, by omega⟩ = e.symm ⟨j.1, by omega⟩ := Subtype.ext hij
    have h2 : (⟨i.1, by omega⟩ : Fin hfin.toFinset.card) = ⟨j.1, by omega⟩ := e.symm.injective h1
    have hval : (⟨i.1, by omega⟩ : Fin hfin.toFinset.card).1 =
        (⟨j.1, by omega⟩ : Fin hfin.toFinset.card).1 := congrArg Fin.val h2
    exact Fin.ext hval
  · have hsub : Set.range f ⊆ R.succ w := by
      rintro _ ⟨i, rfl⟩; exact hf i
    have hnc : (Set.range f).ncard = n + 1 := by
      rw [Set.ncard_range_of_injective f.injective, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub hfin
    omega

/-- Finite directed walk from `u` to `v` whose non-final vertices all lie in `R.succ w`. -/
def WalkInSucc {A : Type u} (R : SetRel A A) (w u v : A) : Prop :=
  ∃ (m : ℕ) (f : Fin (m + 1) → A),
    f 0 = u ∧ f (Fin.last m) = v ∧
    (∀ i : Fin (m + 1), i ≠ Fin.last m → f i ∈ R.succ w) ∧
    (∀ i : Fin m, (f i.castSucc, f i.succ) ∈ R)

/-- Exact local second-order frame correspondent of $\varphi$ at $w \in A$: every $u \in R[w]$
either has a walk with intermediate nodes in $R[w]$ back to $w$, or can reach every $v \in R[w]$
by a walk with intermediate nodes in $R[w]$. -/
def HasPhiCorrespondent {A : Type u} (R : SetRel A A) (w : A) : Prop :=
  ∀ u ∈ R.succ w, WalkInSucc R w u w ∨ ∀ v ∈ R.succ w, WalkInSucc R w u v

lemma HasStarStar.hasPhiCorrespondent {A : Type u} {R : SetRel A A} {w : A}
    (h : HasStarStar R w) : HasPhiCorrespondent R w := by
  intro u hu
  right
  intro v hv
  obtain ⟨m, f, hf0, hfm, hf_succ, hf_step⟩ := h.1 u v hu hv
  exact ⟨m, f, hf0, hfm, fun i _ ↦ hf_succ i, hf_step⟩

/-- Exact local frame correspondence for $\varphi$: $\varphi$ is locally valid at $w$ iff
`HasPhiCorrespondent R w` holds. -/
theorem phi_local_correspondence_iff {A : Type u} (R : SetRel A A) (w : A) (n : ℕ) :
    HasPhiCorrespondent R w ↔ ∀ V : ℕ → Set A, (nonFOFormula n).Satisfies R V w := by
  classical
  refine ⟨fun hcorr V ↦ ?_, fun hvalid ↦ ?_⟩
  · dsimp only [nonFOFormula]
    simp only [satisfies_modalImp, ModalFormula.satisfies_and, ModalFormula.satisfies_neg,
      ModalFormula.satisfies_box, ModalFormula.satisfies_dia, ModalFormula.satisfies_var]
    rintro ⟨hwp, hwq, hind, ⟨u, hwu, hup, huq⟩⟩
    have hwalk_prop : ∀ {m : ℕ} (f : Fin (m + 1) → A),
        (∀ i : Fin (m + 1), i ≠ Fin.last m → f i ∈ R.succ w) →
        (∀ i : Fin m, (f i.castSucc, f i.succ) ∈ R) →
        f 0 ∈ V (n + 1) ∧ f 0 ∈ V (n + 2) →
        ∀ i : Fin (m + 1), f i ∈ V (n + 1) ∧ f i ∈ V (n + 2) := by
      intro m f hf_succ hf_step hf0 i
      induction i using Fin.induction with
      | zero => exact hf0
      | succ j ih =>
        have hj_ne : j.castSucc ≠ Fin.last m := by
          intro h
          have : j.1 = m := congrArg Fin.val h
          have := j.2
          omega
        exact hind (f j.castSucc) (hf_succ j.castSucc hj_ne) ih (f j.succ) (hf_step j)
    rcases hcorr u hwu with ⟨m, f, hf0, hfm, hf_succ, hf_step⟩ | hall
    · have hw_sat := hwalk_prop f hf_succ hf_step (hf0.symm ▸ ⟨hup, huq⟩) (Fin.last m)
      rw [hfm] at hw_sat
      exact False.elim (hwq hw_sat.2)
    · intro v hwv
      obtain ⟨m, f, hf0, hfm, hf_succ, hf_step⟩ := hall v hwv
      have hv_sat := hwalk_prop f hf_succ hf_step (hf0.symm ▸ ⟨hup, huq⟩) (Fin.last m)
      rwa [hfm] at hv_sat
  · intro u hwu
    by_cases hreach_w : WalkInSucc R w u w
    · exact Or.inl hreach_w
    · right
      intro v hwv
      by_contra hreach_v
      let Y : Set A := {y : A | WalkInSucc R w u y}
      have hu_mem_Y : u ∈ Y :=
        ⟨0, ![u], rfl, rfl, fun i hi ↦ False.elim (hi (Fin.ext (by omega))), fun i ↦ Fin.elim0 i⟩
      have hw_not_Y : w ∉ Y := hreach_w
      have hv_not_Y : v ∉ Y := hreach_v
      let V : ℕ → Set A := fun k ↦ if k = n + 1 then Y ∪ {w} else Y
      have hsat := hvalid V
      dsimp only [nonFOFormula, V] at hsat
      simp only [satisfies_modalImp, ModalFormula.satisfies_and, ModalFormula.satisfies_neg,
        ModalFormula.satisfies_box, ModalFormula.satisfies_dia, ModalFormula.satisfies_var,
        ite_eq_left, ite_eq_right (by omega : n + 2 ≠ n + 1)] at hsat
      have hbox_pq : ∀ z, (w, z) ∈ R → z ∈ Y ∪ {w} ∧ z ∈ Y := by
        refine hsat ⟨Or.inr rfl, hw_not_Y, ?_, ⟨u, hwu, Or.inl hu_mem_Y, hu_mem_Y⟩⟩
        intro z hwz ⟨_, hzY⟩ y hzy
        obtain ⟨m, f, hf0, hfm, hf_succ, hf_step⟩ := hzY
        let f' : Fin (m + 2) → A := fun i ↦ if h : i.1 < m + 1 then f ⟨i.1, h⟩ else y
        have hyY : y ∈ Y := by
          refine ⟨m + 1, f', ?_, ?_, ?_, ?_⟩
          · dsimp only [f']
            rw [dite_eq_left (by simp : (0 : Fin (m + 2)).1 < m + 1)]
            exact hf0
          · dsimp only [f']
            rw [dite_eq_right (by simp : ¬ (Fin.last (m + 1)).1 < m + 1)]
          · intro i hi
            have hi_lt : i.1 < m + 1 := by
              have hne : i.1 ≠ m + 1 := fun h ↦ hi (Fin.ext h)
              have hle := i.2
              omega
            dsimp only [f']
            rw [dite_eq_left hi_lt]
            by_cases him : i.1 = m
            · have heq_last : (⟨i.1, hi_lt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext him
              rw [heq_last, hfm]
              exact hwz
            · exact hf_succ ⟨i.1, hi_lt⟩ fun h ↦ him (congrArg Fin.val h)
          · intro i
            dsimp only [f']
            have hcast_lt : i.castSucc.1 < m + 1 := i.2
            rw [dite_eq_left hcast_lt]
            by_cases him : i.1 < m
            · have hsucc_lt : i.succ.1 < m + 1 := Nat.succ_lt_succ him
              rw [dite_eq_left hsucc_lt]
              exact hf_step ⟨i.1, him⟩
            · have heq_m : i.1 = m := by have := i.2; omega
              rw [dite_eq_right (by simp [heq_m] : ¬ i.succ.1 < m + 1)]
              have heq_last : (⟨i.castSucc.1, hcast_lt⟩ : Fin (m + 1)) = Fin.last m :=
                Fin.ext heq_m
              rw [heq_last, hfm]
              exact hzy
        exact ⟨Or.inl hyY, hyY⟩
      exact hv_not_Y (hbox_pq v hwv).2

/-- Example 2.11, Claim 1 ($\Leftarrow$ direction): condition $(\ast\ast)$ at $w$ implies local
validity of $\varphi$ at $w$. -/
theorem hasStarStar_imp_local_phi {A : Type u} {R : SetRel A A} {w : A} (n : ℕ)
    (h : HasStarStar R w) : ∀ V : ℕ → Set A, (nonFOFormula n).Satisfies R V w :=
  (phi_local_correspondence_iff R w n).mp h.hasPhiCorrespondent

/-- Counterexample to the converse of Example 2.11, Claim 1 (`emp`): on the 3-element frame
$\{0, 1, 2\}$ with $R = \{(0, 1), (1, 0), (0, 2), (2, 1)\}$, $0$ is irreflexive with
$R[0] = \{1, 2\}$ having no path from $1$ to $2$ inside $R[0]$ (so $(\ast)$ and $(\ast\ast)$ fail
at $0$), yet $\varphi$ is locally valid at $0$ because every successor of $0$ reaches $0$ via
$1$. -/
theorem claim_phi_converse_counterexample (n : ℕ) :
    let R : SetRel (Fin 3) (Fin 3) := {(0, 1), (1, 0), (0, 2), (2, 1)}
    (∀ V : ℕ → Set (Fin 3), (nonFOFormula n).Satisfies R V 0) ∧ ¬ HasStarStar R 0 := by
  dsimp only
  set R : SetRel (Fin 3) (Fin 3) := {(0, 1), (1, 0), (0, 2), (2, 1)}
  refine ⟨(phi_local_correspondence_iff R 0 n).mp fun u hu ↦ Or.inl ?_, fun hstar ↦ ?_⟩
  · fin_cases u
    · simp [R] at hu
    · refine ⟨1, ![1, 0], rfl, rfl, fun i hi ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · simp [R]
        · exact False.elim (hi rfl)
      · fin_cases i; simp [R]
    · refine ⟨2, ![2, 1, 0], rfl, rfl, fun i hi ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · simp [R]
        · simp [R]
        · exact False.elim (hi rfl)
      · fin_cases i <;> simp [R]
  · obtain ⟨m, f, hf0, hfm, hf_succ, hf_step⟩ :=
      hstar.1 1 2 (by simp [R]) (by simp [R])
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : (1 : Fin 3) = 2 := hf0.symm.trans hfm
      exact absurd this (by decide)
    · have hstep0 : (f 0, f ⟨1, Nat.succ_lt_succ hm_pos⟩) ∈ R := hf_step ⟨0, hm_pos⟩
      rw [hf0] at hstep0
      have hf1_eq_0 : f ⟨1, Nat.succ_lt_succ hm_pos⟩ = 0 := by
        simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hstep0
        rcases hstep0 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · contradiction
        · exact h
        all_goals contradiction
      have hf1_succ : f ⟨1, Nat.succ_lt_succ hm_pos⟩ ∈ R.succ 0 := hf_succ _
      rw [hf1_eq_0] at hf1_succ
      simp [R] at hf1_succ

/-- Refutation of the $(\Rightarrow)$ direction of Example 2.11, Claim 1 (`main.tex:766-768`):
local validity of $\varphi$ at $w$ does not imply condition $(\ast\ast)$ at $w$. -/
theorem not_forall_local_phi_imp_hasStarStar (n : ℕ) :
    ¬ ∀ (A : Type) (R : SetRel A A) (w : A),
      (∀ V : ℕ → Set A, (nonFOFormula n).Satisfies R V w) → HasStarStar R w := by
  intro hall
  obtain ⟨hsat, hnot⟩ := claim_phi_converse_counterexample n
  exact hnot (hall (Fin 3) _ 0 hsat)

end LocalCorrespondence

/-! ### Failure of Modal Preservation Under Ultrafilter Extensions (Example 2.11, Claim 2) -/

section NonPreservation

lemma varsSet_conjList_subset {K : Type u} (l : List (ModalFormula K)) (S : Set K)
    (h : ∀ ψ ∈ l, ψ.varsSet ⊆ S) : (ModalFormula.conjList l).varsSet ⊆ S := by
  induction l with
  | nil => simp [ModalFormula.varsSet_def]
  | cons ψ tl ih =>
    rw [ModalFormula.conjList_cons, ModalFormula.varsSet_def]
    exact Set.union_subset (h ψ (List.mem_cons_self ..))
      (ih fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ))

lemma varsSet_disjList_subset {K : Type u} (l : List (ModalFormula K)) (S : Set K)
    (h : ∀ ψ ∈ l, ψ.varsSet ⊆ S) : (ModalFormula.disjList l).varsSet ⊆ S := by
  induction l with
  | nil => simp [ModalFormula.varsSet_def]
  | cons ψ tl ih =>
    rw [ModalFormula.disjList_cons, ModalFormula.varsSet_def]
    exact Set.union_subset (h ψ (List.mem_cons_self ..))
      (ih fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ))

lemma varsSet_altFormula_subset (n : ℕ) :
    (altFormula n).varsSet ⊆ Set.Iic n := by
  refine varsSet_disjList_subset _ _ fun ψ hψ ↦ ?_
  simp only [List.mem_map, List.mem_range] at hψ
  obtain ⟨m, hm_lt, rfl⟩ := hψ
  simp only [altDisjunct, modalImp]
  rw [ModalFormula.varsSet_def]
  refine Set.union_subset (varsSet_conjList_subset _ _ fun χ hχ ↦ ?_) ?_
  · simp only [List.mem_map, List.mem_range] at hχ
    obtain ⟨i, hi_lt, rfl⟩ := hχ
    exact Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr (by omega))
  · exact Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr (by omega))

lemma varsSet_nonFOFormula_subset (n : ℕ) :
    (nonFOFormula n).varsSet ⊆ {n + 1, n + 2} := by
  intro k hk
  simp only [nonFOFormula, modalImp, ModalFormula.varsSet_def, Set.mem_union,
    Set.mem_singleton_iff] at hk ⊢
  tauto

lemma exists_eq_pure_of_finite_mem {α : Type u} {u : Ultrafilter α} {F : Set α}
    (hfin : F.Finite) (hmem : F ∈ u) : ∃ x ∈ F, u = pure x := by
  refine Set.Finite.induction_on F hfin (motive := fun S _ ↦ S ∈ u → ∃ x ∈ S, u = pure x)
    (fun hempty ↦ False.elim (Ultrafilter.empty_notMem hempty)) ?_ hmem
  intro a S _ _ ih hmem'
  rw [Set.insert_eq] at hmem'
  rcases Ultrafilter.union_mem_iff.mp hmem' with hsing | hrest
  · refine ⟨a, Set.mem_insert _ _, Ultrafilter.ext fun T ↦ ?_⟩
    simp only [Ultrafilter.mem_pure]
    refine ⟨fun hT ↦ ?_, fun hT ↦ Filter.mem_of_superset hsing (Set.singleton_subset_iff.mpr hT)⟩
    by_contra hnot
    have hdisj : ({a} ∩ T : Set α) = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]; rintro rfl; exact hnot
    exact Ultrafilter.empty_notMem (hdisj ▸ Filter.inter_mem hsing hT)
  · obtain ⟨x, hxS, hux⟩ := ih hrest
    exact ⟨x, Set.mem_insert_of_mem _ hxS, hux⟩

/-- Example 2.11, Claim 2 (`emp`): if $\mathcal{A} = \langle A, R \rangle$ is almost bounded
with bound $n$, every infinite-degree node satisfies $(\ast\ast)$ (or `HasPhiCorrespondent`),
and some node $w$ has infinite out-degree with finite pairwise successor intersections
$R[w] \cap R[v]$ for all $v \in R[w]$ and no incoming edge from $R[w]$, then
$\mathcal{A} \Vdash \mathsf{Alt}_n \lor \varphi$ while
$\mathcal{A}^{\mathrm{ue}} \not\Vdash \mathsf{Alt}_n \lor \varphi$. -/
theorem claim_alt_or_phi_not_preserved {A : Type u} {R : SetRel A A} {n : ℕ}
    (hR : IsAlmostBoundedWith R n)
    (hstar : ∀ x ∈ infDegreeNodes R, HasStarStar R x)
    (hw_ex : ∃ w : A, (R.succ w).Infinite ∧
      (∀ v ∈ R.succ w, (R.succ w ∩ R.succ v).Finite) ∧
      Disjoint (R.succ w) (R.pred {w})) :
    ((altFormula n).or (nonFOFormula n)) ∈ ModalFormula.frameLogic ℕ R ∧
      ((altFormula n).or (nonFOFormula n)) ∉ ModalFormula.frameLogic ℕ R.ultrafilterExtension := by
  classical
  refine ⟨fun V x ↦ ?_, fun hvalid ↦ ?_⟩
  · rw [ModalFormula.satisfies_or]
    by_cases hx : x ∈ infDegreeNodes R
    · exact Or.inr (hasStarStar_imp_local_phi n (hstar x hx) V)
    · left
      have hb := hR.2 x hx
      exact (altFormula_local_correspondence_of_finite hb.2.2.1 n).mpr hb.2.2.2 V
  · obtain ⟨w, hw_succ, hw_inter, hw_disj⟩ := hw_ex
    let fam : Set (Set A) := insert (R.succ w) {S : Set A | ∃ F : Set A, F.Finite ∧ S = Fᶜ}
    have hgen_ne : (Filter.generate fam).NeBot := by
      refine Filter.generate_neBot_iff.mpr fun G hG_sub hG_fin ↦ ?_
      let F_union : Set A := ⋃₀ {F : Set A | F.Finite ∧ Fᶜ ∈ G}
      have hF_fin : F_union.Finite := by
        refine Set.Finite.sUnion ?_ (fun F hF ↦ hF.1)
        refine (hG_fin.preimage (f := fun F : Set A ↦ Fᶜ)
          (fun _ _ _ _ h ↦ compl_injective h)).subset fun F hF ↦ hF.2
      obtain ⟨z, hz_w, hz_not_F⟩ := (hw_succ.sdiff hF_fin).nonempty
      refine ⟨z, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
      rcases hG_sub hS with rfl | ⟨F, hF_fin', rfl⟩
      · exact hz_w
      · exact fun hzF ↦ hz_not_F (Set.mem_sUnion.mpr ⟨F, ⟨hF_fin', hS⟩, hzF⟩)
    let _ : (Filter.generate fam).NeBot := hgen_ne
    let u : Ultrafilter A := Ultrafilter.of (Filter.generate fam)
    have hu_fam : ∀ S ∈ fam, S ∈ u := fun S hS ↦
      Ultrafilter.of_le (Filter.generate fam) (Filter.mem_generate_of_mem hS)
    have hsucc_w_mem_u : R.succ w ∈ u := hu_fam (R.succ w) (Set.mem_insert _ _)
    have hfin_notMem_u : ∀ F : Set A, F.Finite → F ∉ u := by
      intro F hF hFu
      have hcompl_mem : Fᶜ ∈ u := hu_fam Fᶜ (Set.mem_insert_of_mem _ ⟨F, hF, rfl⟩)
      exact Ultrafilter.compl_notMem_iff.mpr hFu hcompl_mem
    have hu_not_pure : ∀ a : A, u ≠ pure a := by
      intro a heq
      exact hfin_notMem_u {a} (Set.finite_singleton a) (heq ▸ Ultrafilter.mem_pure.mpr rfl)
    have hwu_ue : (pure w, u) ∈ R.ultrafilterExtension :=
      SetRel.mem_ultrafilterExtension_pure_left.mpr hsucc_w_mem_u
    have hnot_corr : ¬ HasPhiCorrespondent R.ultrafilterExtension (pure w) := by
      intro hcorr
      obtain ⟨v₀, hv₀⟩ := hw_succ.nonempty
      have hv₀_ue : pure v₀ ∈ R.ultrafilterExtension.succ (pure w) :=
        SetRel.pure_mem_ultrafilterExtension_iff.mpr hv₀
      have hwalk_pure : ∀ (z : Ultrafilter A),
          z ∈ R.ultrafilterExtension.succ (pure w) →
          WalkInSucc R.ultrafilterExtension (pure w) (pure v₀) z → ∃ v : A, z = pure v := by
        rintro z hz_succ ⟨m, f, hf0, hfm, hf_succ, hf_step⟩
        suffices ∀ i : Fin (m + 1), ∃ v : A, f i = pure v by
          obtain ⟨v_last, hv_last⟩ := this (Fin.last m)
          exact ⟨v_last, hfm.symm.trans hv_last⟩
        intro i
        induction i using Fin.induction with
        | zero => exact ⟨v₀, hf0⟩
        | succ j ih =>
          obtain ⟨v, hv_eq⟩ := ih
          have hj_ne : j.castSucc ≠ Fin.last m := by
            intro h
            have : j.1 = m := congrArg Fin.val h
            have := j.2
            omega
          have hv_succ_w : v ∈ R.succ w :=
            SetRel.pure_mem_ultrafilterExtension_iff.mp (hv_eq ▸ hf_succ j.castSucc hj_ne)
          have hstep : (pure v, f j.succ) ∈ R.ultrafilterExtension := hv_eq ▸ hf_step j
          have hjsucc_in_w : f j.succ ∈ R.ultrafilterExtension.succ (pure w) := by
            by_cases hlast : j.succ = Fin.last m
            · rw [hlast, hfm]; exact hz_succ
            · exact hf_succ j.succ hlast
          by_contra hnot_p
          push Not at hnot_p
          have hsucc_v_mem : R.succ v ∈ f j.succ :=
            SetRel.mem_ultrafilterExtension_pure_left.mp hstep
          have hsucc_w_mem : R.succ w ∈ f j.succ :=
            SetRel.mem_ultrafilterExtension_pure_left.mp hjsucc_in_w
          have hinter_mem : R.succ w ∩ R.succ v ∈ f j.succ :=
            Filter.inter_mem hsucc_w_mem hsucc_v_mem
          obtain ⟨z', _, hz_eq⟩ :=
            exists_eq_pure_of_finite_mem (hw_inter v hv_succ_w) hinter_mem
          exact hnot_p z' hz_eq
      rcases hcorr (pure v₀) hv₀_ue with hwalk_w | hall
      · obtain ⟨m, f, hf0, hfm, hf_succ, hf_step⟩ := hwalk_w
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hv₀_w : v₀ = w := Ultrafilter.pure_injective (hf0.symm.trans hfm)
          exact Set.disjoint_left.mp hw_disj hv₀ ⟨w, rfl, hv₀_w ▸ hv₀⟩
        · have hlast_pred : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
            intro h; have : m - 1 = m := congrArg Fin.val h; omega
          have hlast_step := hf_step ⟨m - 1, by omega⟩
          have hsucc_eq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by
            ext; dsimp; omega
          have hcast_eq : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
          rw [hcast_eq, hsucc_eq, hfm] at hlast_step
          obtain ⟨v_prev, hv_prev⟩ :=
            hwalk_pure (f ⟨m - 1, by omega⟩) (hf_succ _ hlast_pred)
              ⟨m - 1, fun i ↦ f ⟨i.1, by omega⟩, hf0, rfl,
                fun i hi ↦ hf_succ ⟨i.1, by omega⟩ fun h ↦ by
                  have : i.1 = m := congrArg Fin.val h; have := i.2; omega,
                fun i ↦ hf_step ⟨i.1, by omega⟩⟩
          have hv_prev_succ : v_prev ∈ R.succ w :=
            SetRel.pure_mem_ultrafilterExtension_iff.mp (hv_prev ▸ hf_succ _ hlast_pred)
          have hv_prev_pred : v_prev ∈ R.pred {w} :=
            ⟨w, rfl, SetRel.pure_mem_ultrafilterExtension_iff.mp (hv_prev ▸ hlast_step)⟩
          exact Set.disjoint_left.mp hw_disj hv_prev_succ hv_prev_pred
      · obtain ⟨v_u, hv_u⟩ := hwalk_pure u hwu_ue (hall u hwu_ue)
        exact hu_not_pure v_u hv_u
    have hnot_phi : ∃ V_φ : ℕ → Set (Ultrafilter A),
        ¬ (nonFOFormula n).Satisfies R.ultrafilterExtension V_φ (pure w) := by
      by_contra hall
      push Not at hall
      exact hnot_corr ((phi_local_correspondence_iff R.ultrafilterExtension (pure w) n).mpr hall)
    obtain ⟨V_φ, hV_φ⟩ := hnot_phi
    have hnot_alt : ∃ V_alt : ℕ → Set (Ultrafilter A),
        ¬ (altFormula n).Satisfies R.ultrafilterExtension V_alt (pure w) := by
      by_contra hall
      push Not at hall
      have hiff := (altFormula_local_correspondence R.ultrafilterExtension (pure w) n).mp hall
      have hcard_le : Cardinal.lift.{u} (#(Fin (n + 1))) ≤ Cardinal.lift.{0} (#(R.succ w)) := by
        have hinf_le : (ℵ₀ : Cardinal.{u}) ≤ #(R.succ w) :=
          Cardinal.infinite_iff.mp hw_succ.to_subtype
        have hfin_lt : ((n + 1 : ℕ) : Cardinal.{u}) < ℵ₀ := Cardinal.natCast_lt_aleph0
        push_cast at hfin_lt
        have h1 : (n + 1 : Cardinal.{u}) ≤ #(R.succ w) := le_of_lt (lt_of_lt_of_le hfin_lt hinf_le)
        simpa using h1
      obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hcard_le
      refine hiff ⟨⟨fun i ↦ pure (g i).1,
          fun i j hij ↦ g.injective (Subtype.ext (Ultrafilter.pure_injective hij))⟩,
        fun i ↦ SetRel.pure_mem_ultrafilterExtension_iff.mpr (g i).2⟩
    obtain ⟨V_alt, hV_alt⟩ := hnot_alt
    let V : ℕ → Set (Ultrafilter A) := fun k ↦ if k ≤ n then V_alt k else V_φ k
    have hsat_V := hvalid V (pure w)
    rw [ModalFormula.satisfies_or] at hsat_V
    rcases hsat_V with halt | hphi
    · apply hV_alt
      refine ((altFormula n).satisfies_congr_varsSet fun k hk ↦ ?_).mp halt
      have hle : k ≤ n := Set.mem_Iic.mp (varsSet_altFormula_subset n hk)
      simp [V, hle]
    · apply hV_φ
      refine ((nonFOFormula n).satisfies_congr_varsSet fun k hk ↦ ?_).mp hphi
      have hmem := varsSet_nonFOFormula_subset n hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hgt : ¬ k ≤ n := by omega
      simp [V, hgt]

/-- Concrete almost bounded Kripke frame on $\mathbb{N}$ (with bound $d = 3$) witnessing Example
2.11: $R = \{(0, m) \mid m > 0\} \cup \{(m, m+1) \mid m > 0\} \cup \{(m+2, m+1) \mid m > 0\}$. -/
def concreteModalNonPresRel : SetRel ℕ ℕ :=
  {p : ℕ × ℕ | (p.1 = 0 ∧ 0 < p.2) ∨ (0 < p.1 ∧ (p.2 = p.1 + 1 ∨ (1 < p.1 ∧ p.1 = p.2 + 1)))}

theorem exists_concrete_almostBounded_modal_nonpreservation :
    IsAlmostBoundedWith concreteModalNonPresRel 3 ∧
      ((altFormula 3).or (nonFOFormula 3)) ∈ ModalFormula.frameLogic ℕ concreteModalNonPresRel ∧
      ((altFormula 3).or (nonFOFormula 3)) ∉
        ModalFormula.frameLogic ℕ concreteModalNonPresRel.ultrafilterExtension := by
  have hsucc0 : concreteModalNonPresRel.succ 0 = {m : ℕ | 0 < m} := by
    ext m
    change (0, m) ∈ concreteModalNonPresRel ↔ 0 < m
    simp [concreteModalNonPresRel]
  have hsucc0_inf : (concreteModalNonPresRel.succ 0).Infinite := by
    rw [hsucc0]
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
      (fun _ _ h ↦ ?_) (fun _ ↦ ?_)
    · dsimp only at h; omega
    · simp
  have hinf_eq : infDegreeNodes concreteModalNonPresRel = {0} := by
    ext x
    simp only [infDegreeNodes_def, hasInfiniteDegree_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Or.inr hsucc0_inf⟩
    by_contra hx0
    have hpred_sub : concreteModalNonPresRel.pred {x} ⊆ {0, x - 1, x + 1} := by
      rintro y ⟨z, hz, hyz⟩
      rw [Set.mem_singleton_iff] at hz; subst hz
      simp only [concreteModalNonPresRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyz ⊢
      omega
    have hsucc_sub : concreteModalNonPresRel.succ x ⊆ {x - 1, x + 1} := by
      intro y hy
      simp only [SetRel.mem_succ_iff, concreteModalNonPresRel, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      omega
    rcases hx with hpred_inf | hsucc_inf
    · exact hpred_inf (Set.Finite.subset (by simp) hpred_sub)
    · exact hsucc_inf (Set.Finite.subset (by simp) hsucc_sub)
  have hAB : IsAlmostBoundedWith concreteModalNonPresRel 3 := by
    refine ⟨by rw [hinf_eq]; exact Set.finite_singleton 0, fun x hx ↦ ?_⟩
    rw [hinf_eq, Set.mem_singleton_iff] at hx
    have hpred_sub : concreteModalNonPresRel.pred {x} ⊆ {0, x - 1, x + 1} := by
      rintro y ⟨z, hz, hyz⟩
      rw [Set.mem_singleton_iff] at hz; subst hz
      simp only [concreteModalNonPresRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyz ⊢
      omega
    have hsucc_sub : concreteModalNonPresRel.succ x ⊆ {x - 1, x + 1} := by
      intro y hy
      simp only [SetRel.mem_succ_iff, concreteModalNonPresRel, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      omega
    have hfin3 : ({0, x - 1, x + 1} : Set ℕ).Finite := by simp
    have hfin2 : ({x - 1, x + 1} : Set ℕ).Finite := by simp
    refine ⟨hfin3.subset hpred_sub, ?_, hfin2.subset hsucc_sub, ?_⟩
    · calc (concreteModalNonPresRel.pred {x}).ncard
          _ ≤ ({0, x - 1, x + 1} : Set ℕ).ncard := Set.ncard_le_ncard hpred_sub hfin3
          _ ≤ 3 := by
            have := Set.ncard_insert_le 0 {x - 1, x + 1}
            have := Set.ncard_insert_le (x - 1) {x + 1}
            simp at *
            omega
    · calc (concreteModalNonPresRel.succ x).ncard
          _ ≤ ({x - 1, x + 1} : Set ℕ).ncard := Set.ncard_le_ncard hsucc_sub hfin2
          _ ≤ 3 := by
            have := Set.ncard_insert_le (x - 1) {x + 1}
            simp at *
  have hstar : ∀ x ∈ infDegreeNodes concreteModalNonPresRel,
      HasStarStar concreteModalNonPresRel x := by
    intro x hx
    rw [hinf_eq, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨fun u v hu hv ↦ ?_, Or.inl fun h00 ↦ by
      simp [concreteModalNonPresRel] at h00⟩
    rw [hsucc0, Set.mem_ofPred_eq] at hu hv
    by_cases huv : u ≤ v
    · refine ⟨v - u, fun i ↦ u + i.1, by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        have hlast : (Fin.last (v - u)).1 = v - u := Fin.val_last (v - u)
        omega
      · rw [hsucc0, Set.mem_ofPred_eq]; dsimp only; omega
      · simp only [concreteModalNonPresRel, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
        omega
    · refine ⟨u - v, fun i ↦ u - i.1, by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        have hlast : (Fin.last (u - v)).1 = u - v := Fin.val_last (u - v)
        omega
      · rw [hsucc0, Set.mem_ofPred_eq]; dsimp only; omega
      · simp only [concreteModalNonPresRel, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
        omega
  have hinter : ∀ v ∈ concreteModalNonPresRel.succ 0,
      (concreteModalNonPresRel.succ 0 ∩ concreteModalNonPresRel.succ v).Finite := by
    intro v hv
    rw [hsucc0, Set.mem_ofPred_eq] at hv
    refine Set.Finite.subset (s := {v - 1, v + 1}) (by simp) fun y ⟨_, hy⟩ ↦ ?_
    simp only [SetRel.mem_succ_iff, concreteModalNonPresRel, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    omega
  have hdisj : Disjoint (concreteModalNonPresRel.succ 0) (concreteModalNonPresRel.pred {0}) := by
    rw [Set.disjoint_left]
    rintro x _ ⟨z, hz, hxz⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [concreteModalNonPresRel, Set.mem_ofPred_eq] at hxz
    omega
  obtain ⟨h1, h2⟩ := claim_alt_or_phi_not_preserved hAB hstar ⟨0, hsucc0_inf, hinter, hdisj⟩
  exact ⟨hAB, h1, h2⟩

/-! ### Counterexamples to the Unguarded Halves of Example 2.11, Claim 2 -/

/-- Symmetric star-ray Kripke frame on $\mathbb{N}$:
$R = \{(0, m), (m, 0) \mid m > 0\} \cup \{(m, m + 1), (m + 1, m) \mid m > 0\}$. -/
def symmetricStarRayRel : SetRel ℕ ℕ :=
  {p : ℕ × ℕ | (p.1 = 0 ∧ 0 < p.2) ∨ (p.2 = 0 ∧ 0 < p.1) ∨
    (0 < p.1 ∧ 0 < p.2 ∧ (p.2 = p.1 + 1 ∨ p.1 = p.2 + 1))}

/-- Counterexample to the second half of Example 2.11, Claim 2 (`main.tex:799-807`) without
`Disjoint (R.succ w) (R.pred {w})`: for every $n \ge 3$, `symmetricStarRayRel` is almost bounded
with bound $n$, satisfies $(\ast\ast)$ on all of `infDegreeNodes`, and has an infinite-out-degree
node $w = 0$ with finite intersections $R[0] \cap R[v]$ for all $v \in R[0]$, yet both
$\mathcal{A} \Vdash \mathsf{Alt}_n \lor \varphi$ and
$\mathcal{A}^{\mathrm{ue}} \Vdash \mathsf{Alt}_n \lor \varphi$ hold. -/
theorem claim_alt_or_phi_ue_counterexample_without_disjoint {n : ℕ} (hn : 3 ≤ n) :
    IsAlmostBoundedWith symmetricStarRayRel n ∧
      (∀ x ∈ infDegreeNodes symmetricStarRayRel, HasStarStar symmetricStarRayRel x) ∧
      (∃ w : ℕ, (symmetricStarRayRel.succ w).Infinite ∧
        ∀ v ∈ symmetricStarRayRel.succ w,
          (symmetricStarRayRel.succ w ∩ symmetricStarRayRel.succ v).Finite) ∧
      ((altFormula n).or (nonFOFormula n)) ∈ ModalFormula.frameLogic ℕ symmetricStarRayRel ∧
      ((altFormula n).or (nonFOFormula n)) ∈
        ModalFormula.frameLogic ℕ symmetricStarRayRel.ultrafilterExtension := by
  have hsucc0 : symmetricStarRayRel.succ 0 = {m : ℕ | 0 < m} := by
    ext m
    change (0, m) ∈ symmetricStarRayRel ↔ 0 < m
    simp [symmetricStarRayRel]
  have hpred0 : symmetricStarRayRel.pred {0} = {m : ℕ | 0 < m} := by
    ext m
    simp [SetRel.mem_pred_iff, symmetricStarRayRel]
  have hsucc0_inf : (symmetricStarRayRel.succ 0).Infinite := by
    rw [hsucc0]
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
      (fun _ _ h ↦ ?_) (fun _ ↦ ?_)
    · dsimp only at h; omega
    · simp
  have hsucc_sub_pos : ∀ {x : ℕ}, x ≠ 0 → symmetricStarRayRel.succ x ⊆ {0, x - 1, x + 1} := by
    intro x hx y hy
    simp only [SetRel.mem_succ_iff, symmetricStarRayRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢
    omega
  have hpred_sub_pos : ∀ {x : ℕ}, x ≠ 0 → symmetricStarRayRel.pred {x} ⊆ {0, x - 1, x + 1} := by
    rintro x hx y ⟨z, hz, hyz⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [symmetricStarRayRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hyz ⊢
    omega
  have hinf_eq : infDegreeNodes symmetricStarRayRel = {0} := by
    ext x
    simp only [infDegreeNodes_def, hasInfiniteDegree_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Or.inr hsucc0_inf⟩
    by_contra hx0
    rcases hx with hpred_inf | hsucc_inf
    · exact hpred_inf (Set.Finite.subset (by simp) (hpred_sub_pos hx0))
    · exact hsucc_inf (Set.Finite.subset (by simp) (hsucc_sub_pos hx0))
  have hAB3 : IsAlmostBoundedWith symmetricStarRayRel 3 := by
    refine ⟨by rw [hinf_eq]; exact Set.finite_singleton 0, fun x hx ↦ ?_⟩
    rw [hinf_eq, Set.mem_singleton_iff] at hx
    have hfin3 : ({0, x - 1, x + 1} : Set ℕ).Finite := by simp
    have hcard3 : ({0, x - 1, x + 1} : Set ℕ).ncard ≤ 3 := by
      have := Set.ncard_insert_le 0 {x - 1, x + 1}
      have := Set.ncard_insert_le (x - 1) {x + 1}
      simp at *; omega
    exact ⟨hfin3.subset (hpred_sub_pos hx),
      (Set.ncard_le_ncard (hpred_sub_pos hx) hfin3).trans hcard3,
      hfin3.subset (hsucc_sub_pos hx),
      (Set.ncard_le_ncard (hsucc_sub_pos hx) hfin3).trans hcard3⟩
  have hAB : IsAlmostBoundedWith symmetricStarRayRel n := hAB3.mono hn
  have hstar : ∀ x ∈ infDegreeNodes symmetricStarRayRel, HasStarStar symmetricStarRayRel x := by
    intro x hx
    rw [hinf_eq, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨fun u v hu hv ↦ ?_, Or.inl fun h00 ↦ by simp [symmetricStarRayRel] at h00⟩
    rw [hsucc0, Set.mem_ofPred_eq] at hu hv
    by_cases huv : u ≤ v
    · refine ⟨v - u, fun i ↦ u + i.1, by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        have hlast : (Fin.last (v - u)).1 = v - u := Fin.val_last (v - u)
        omega
      · rw [hsucc0, Set.mem_ofPred_eq]; dsimp only; omega
      · simp only [symmetricStarRayRel, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
        omega
    · refine ⟨u - v, fun i ↦ u - i.1, by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        have hlast : (Fin.last (u - v)).1 = u - v := Fin.val_last (u - v)
        omega
      · rw [hsucc0, Set.mem_ofPred_eq]; dsimp only; omega
      · simp only [symmetricStarRayRel, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
        omega
  have hinter : ∀ v ∈ symmetricStarRayRel.succ 0,
      (symmetricStarRayRel.succ 0 ∩ symmetricStarRayRel.succ v).Finite := by
    intro v hv
    rw [hsucc0, Set.mem_ofPred_eq] at hv
    exact ((Set.Finite.subset (by simp) (hsucc_sub_pos (by omega)))).subset Set.inter_subset_right
  have hbase : ((altFormula n).or (nonFOFormula n)) ∈
      ModalFormula.frameLogic ℕ symmetricStarRayRel := by
    intro V x
    rw [ModalFormula.satisfies_or]
    by_cases hx : x ∈ infDegreeNodes symmetricStarRayRel
    · exact Or.inr (hasStarStar_imp_local_phi n (hstar x hx) V)
    · have hb := hAB.2 x hx
      exact Or.inl ((altFormula_local_correspondence_of_finite hb.2.2.1 n).mpr hb.2.2.2 V)
  have hS_bdd2 : IsBoundedWith (boundedPart symmetricStarRayRel) 2 := by
    intro x
    have hbp_succ : (boundedPart symmetricStarRayRel).succ x ⊆ {x - 1, x + 1} := by
      intro y hy
      rw [SetRel.mem_succ_iff, mem_boundedPart_iff, hinf_eq, Set.mem_singleton_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with ⟨hy_rel, hx0, hy0⟩
      simp only [symmetricStarRayRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy_rel ⊢
      omega
    have hbp_pred : (boundedPart symmetricStarRayRel).pred {x} ⊆ {x - 1, x + 1} := by
      rintro y ⟨z, hz, hyz⟩
      rw [Set.mem_singleton_iff] at hz; subst hz
      rw [mem_boundedPart_iff, hinf_eq, Set.mem_singleton_iff, Set.mem_singleton_iff] at hyz
      rcases hyz with ⟨hyz_rel, hy0, hx0⟩
      simp only [symmetricStarRayRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyz_rel ⊢
      omega
    have hfin2 : ({x - 1, x + 1} : Set ℕ).Finite := by simp
    have hcard2 : ({x - 1, x + 1} : Set ℕ).ncard ≤ 2 := by
      have := Set.ncard_insert_le (x - 1) {x + 1}
      simp at *
    exact ⟨hfin2.subset hbp_pred, (Set.ncard_le_ncard hbp_pred hfin2).trans hcard2,
      hfin2.subset hbp_succ, (Set.ncard_le_ncard hbp_succ hfin2).trans hcard2⟩
  have hue : ((altFormula n).or (nonFOFormula n)) ∈
      ModalFormula.frameLogic ℕ symmetricStarRayRel.ultrafilterExtension := by
    intro V u
    rw [ModalFormula.satisfies_or]
    by_cases hu0 : u = pure 0
    · subst hu0
      right
      refine (phi_local_correspondence_iff
        symmetricStarRayRel.ultrafilterExtension (pure 0) n).mp (fun v hv ↦ Or.inl ?_) V
      have hv0 : (v, pure 0) ∈ symmetricStarRayRel.ultrafilterExtension := by
        rw [SetRel.mem_ultrafilterExtension_pure_right, hpred0, ← hsucc0]
        exact SetRel.mem_ultrafilterExtension_pure_left.mp hv
      refine ⟨1, ![v, pure 0], rfl, rfl, fun i hi ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · exact hv
        · exact False.elim (hi rfl)
      · fin_cases i; exact hv0
    · left
      by_cases hup : ∃ a : ℕ, u = pure a
      · obtain ⟨a, rfl⟩ := hup
        have ha0 : a ≠ 0 := fun h ↦ hu0 (congrArg pure h)
        have ha_not_inf : a ∉ infDegreeNodes symmetricStarRayRel := by
          rw [hinf_eq, Set.mem_singleton_iff]; exact ha0
        have hb := hAB.2 a ha_not_inf
        have hsub : symmetricStarRayRel.ultrafilterExtension.succ (pure a) ⊆
            pure '' (symmetricStarRayRel.succ a) := by
          intro v hv
          have hmem : symmetricStarRayRel.succ a ∈ v :=
            SetRel.mem_ultrafilterExtension_pure_left.mp hv
          obtain ⟨y, hy, rfl⟩ := exists_eq_pure_of_finite_mem hb.2.2.1 hmem
          exact ⟨y, hy, rfl⟩
        have hfin_img : (pure '' (symmetricStarRayRel.succ a) : Set (Ultrafilter ℕ)).Finite :=
          hb.2.2.1.image pure
        have hfin_ue : (symmetricStarRayRel.ultrafilterExtension.succ (pure a)).Finite :=
          hfin_img.subset hsub
        have hle_ue : (symmetricStarRayRel.ultrafilterExtension.succ (pure a)).ncard ≤ n :=
          (Set.ncard_le_ncard hsub hfin_img).trans
            ((Set.ncard_image_le hb.2.2.1).trans hb.2.2.2)
        exact (altFormula_local_correspondence_of_finite hfin_ue n).mpr hle_ue V
      · push Not at hup
        have hbp_ue := hS_bdd2.ultrafilterExtension u
        have hsub : symmetricStarRayRel.ultrafilterExtension.succ u ⊆
            insert (pure 0) ((boundedPart symmetricStarRayRel).ultrafilterExtension.succ u) := by
          intro v hv
          by_cases hvp : ∃ b : ℕ, v = pure b
          · obtain ⟨b, rfl⟩ := hvp
            by_cases hb0 : b = 0
            · subst hb0; exact Set.mem_insert _ _
            · have hb_not_inf : b ∉ infDegreeNodes symmetricStarRayRel := by
                rw [hinf_eq, Set.mem_singleton_iff]; exact hb0
              have hpred_mem : symmetricStarRayRel.pred {b} ∈ u :=
                SetRel.mem_ultrafilterExtension_pure_right.mp hv
              obtain ⟨y, _, hyu⟩ :=
                exists_eq_pure_of_finite_mem (hAB.2 b hb_not_inf).1 hpred_mem
              exact False.elim (hup y hyu)
          · push Not at hvp
            exact Set.mem_insert_of_mem _
              ((mem_ultrafilterExtension_boundedPart_iff_of_nonprincipal
                hAB.isAlmostBounded hup hvp).mp hv)
        have hfin_ins :
            (insert (pure 0)
              ((boundedPart symmetricStarRayRel).ultrafilterExtension.succ u)).Finite :=
          hbp_ue.2.2.1.insert (pure 0)
        have hfin_ue : (symmetricStarRayRel.ultrafilterExtension.succ u).Finite :=
          hfin_ins.subset hsub
        have hle_ins :
            (insert (pure 0)
              ((boundedPart symmetricStarRayRel).ultrafilterExtension.succ u)).ncard ≤ n := by
          have h1 := Set.ncard_insert_le (pure 0)
            ((boundedPart symmetricStarRayRel).ultrafilterExtension.succ u)
          have h2 := hbp_ue.2.2.2
          omega
        exact (altFormula_local_correspondence_of_finite hfin_ue n).mpr
          ((Set.ncard_le_ncard hsub hfin_ins).trans hle_ins) V
  exact ⟨hAB, hstar, ⟨0, hsucc0_inf, hinter⟩, hbase, hue⟩

/-- Refutation of the unguarded second half of Example 2.11, Claim 2 (`main.tex:799-807`):
without `Disjoint (R.succ w) (R.pred {w})`, the hypotheses of `main.tex:799` (even strengthened to
$(\ast\ast)$ on all `infDegreeNodes`) do not imply
$\mathcal{A}^{\mathrm{ue}} \not\Vdash \mathsf{Alt}_n \lor \varphi$. -/
theorem not_claim_alt_or_phi_ue_without_disjoint :
    ¬ ∀ (A : Type) (R : SetRel A A) (n : ℕ),
      IsAlmostBoundedWith R n →
      (∀ x ∈ infDegreeNodes R, HasStarStar R x) →
      (∃ w : A, (R.succ w).Infinite ∧
        ∀ v ∈ R.succ w, (R.succ w ∩ R.succ v).Finite) →
      ((altFormula n).or (nonFOFormula n)) ∉ ModalFormula.frameLogic ℕ R.ultrafilterExtension := by
  intro hall
  obtain ⟨hAB, hstar, hw, _, hue⟩ :=
    claim_alt_or_phi_ue_counterexample_without_disjoint (le_refl 3)
  exact hall ℕ symmetricStarRayRel 3 hAB hstar hw hue

/-- Almost bounded Kripke frame on $\mathbb{N}$ separating infinite out-degree from
`infDegreeNodes`: vertex $0$ has out-neighbors $\{m \mid m \ge n + 3\}$ forming a bidirectional
ray, while vertex $1$ has infinite in-degree from $\{m \mid m \ge n + 3\}$ and $n + 1$ dead-end
out-neighbors $\{2, \dots, n + 2\}$. -/
def infInDegreeFanRel (n : ℕ) : SetRel ℕ ℕ :=
  {p : ℕ × ℕ |
    (p.1 = 0 ∧ n + 3 ≤ p.2) ∨
    (n + 3 ≤ p.1 ∧ p.2 = 1) ∨
    (p.1 = 1 ∧ 2 ≤ p.2 ∧ p.2 ≤ n + 2) ∨
    (n + 3 ≤ p.1 ∧ n + 3 ≤ p.2 ∧ (p.2 = p.1 + 1 ∨ p.1 = p.2 + 1))}

/-- Counterexample to the first half of Example 2.11, Claim 2 (`main.tex:799-804`) when $(\ast\ast)$
is assumed only at nodes of infinite out-degree: for every $n \ge 3$, `infInDegreeFanRel n` is
almost bounded with bound $n$ (and `boundedPart` bounded by $n$), satisfies $(\ast\ast)$ at every
node of infinite out-degree, and has an infinite-out-degree node $w = 0$ with finite intersections
$R[0] \cap R[v]$ and `Disjoint (R.succ 0) (R.pred {0})`, yet
$\mathcal{A} \not\Vdash \mathsf{Alt}_n \lor \varphi$. -/
theorem claim_alt_or_phi_base_counterexample_infOutDegree_only {n : ℕ} (hn : 3 ≤ n) :
    IsAlmostBoundedWith (infInDegreeFanRel n) n ∧
      IsBoundedWith (boundedPart (infInDegreeFanRel n)) n ∧
      (∀ x : ℕ, ((infInDegreeFanRel n).succ x).Infinite → HasStarStar (infInDegreeFanRel n) x) ∧
      (∃ w : ℕ, ((infInDegreeFanRel n).succ w).Infinite ∧
        (∀ v ∈ (infInDegreeFanRel n).succ w,
          ((infInDegreeFanRel n).succ w ∩ (infInDegreeFanRel n).succ v).Finite) ∧
        Disjoint ((infInDegreeFanRel n).succ w) ((infInDegreeFanRel n).pred {w})) ∧
      ((altFormula n).or (nonFOFormula n)) ∉ ModalFormula.frameLogic ℕ (infInDegreeFanRel n) := by
  let R := infInDegreeFanRel n
  have hsucc0 : R.succ 0 = {m : ℕ | n + 3 ≤ m} := by
    ext m
    change (0, m) ∈ infInDegreeFanRel n ↔ n + 3 ≤ m
    simp [infInDegreeFanRel]
  have hsucc0_inf : (R.succ 0).Infinite := by
    rw [hsucc0]
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ n + 3 + k)
      (fun _ _ h ↦ ?_) (fun _ ↦ ?_)
    · dsimp only at h; omega
    · simp
  have hpred1 : R.pred {1} = {m : ℕ | n + 3 ≤ m} := by
    ext m
    simp only [SetRel.mem_pred_iff, Set.mem_singleton_iff, R, infInDegreeFanRel,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, rfl, h⟩; omega
    · intro hm; exact ⟨1, rfl, Or.inr (Or.inl ⟨hm, rfl⟩)⟩
  have hpred1_inf : (R.pred {1}).Infinite := by
    rw [hpred1, ← hsucc0]; exact hsucc0_inf
  have hsucc1_sub : R.succ 1 ⊆ {y : ℕ | y ≤ n + 2} := by
    intro y hy
    simp only [SetRel.mem_succ_iff, R, infInDegreeFanRel, Set.mem_ofPred_eq] at hy ⊢
    omega
  have hsucc1_fin : (R.succ 1).Finite := (Set.finite_le_nat (n + 2)).subset hsucc1_sub
  have hsucc_sub_other : ∀ {x : ℕ}, x ≠ 0 → x ≠ 1 → R.succ x ⊆ {1, x - 1, x + 1} := by
    intro x hx0 hx1 y hy
    simp only [SetRel.mem_succ_iff, R, infInDegreeFanRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢
    omega
  have hpred_sub_other : ∀ {x : ℕ}, x ≠ 0 → x ≠ 1 → R.pred {x} ⊆ {0, 1, x - 1, x + 1} := by
    rintro x hx0 hx1 y ⟨z, hz, hyz⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hyz ⊢
    omega
  have hpred_le3_other :
      ∀ {x : ℕ}, x ≠ 0 → x ≠ 1 → (R.pred {x}).Finite ∧ (R.pred {x}).ncard ≤ 3 := by
    intro x hx0 hx1
    by_cases hfan : x ≤ n + 2
    · have hsub1 : R.pred {x} ⊆ {1} := by
        rintro y ⟨z, hz, hyz⟩
        rw [Set.mem_singleton_iff] at hz; subst hz
        simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hyz ⊢
        omega
      exact ⟨(Set.finite_singleton 1).subset hsub1,
        (Set.ncard_le_ncard hsub1 (Set.finite_singleton 1)).trans (by simp)⟩
    · have hsub3 : R.pred {x} ⊆ {0, x - 1, x + 1} := by
        rintro y ⟨z, hz, hyz⟩
        rw [Set.mem_singleton_iff] at hz; subst hz
        simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hyz ⊢
        omega
      have hfin3 : ({0, x - 1, x + 1} : Set ℕ).Finite := by simp
      have hcard3 : ({0, x - 1, x + 1} : Set ℕ).ncard ≤ 3 := by
        have := Set.ncard_insert_le 0 {x - 1, x + 1}
        have := Set.ncard_insert_le (x - 1) {x + 1}
        simp at *; omega
      exact ⟨hfin3.subset hsub3, (Set.ncard_le_ncard hsub3 hfin3).trans hcard3⟩
  have hinf_eq : infDegreeNodes R = {0, 1} := by
    ext x
    simp only [infDegreeNodes_def, hasInfiniteDegree_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      rcases hx with hp | hs
      · exact hp (hpred_le3_other hnot.1 hnot.2).1
      · exact hs (Set.Finite.subset (by simp) (hsucc_sub_other hnot.1 hnot.2))
    · rintro (rfl | rfl)
      · exact Or.inr hsucc0_inf
      · exact Or.inl hpred1_inf
  have hAB3 : IsAlmostBoundedWith R 3 := by
    refine ⟨by rw [hinf_eq]; simp, fun x hx ↦ ?_⟩
    rw [hinf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    push Not at hx
    obtain ⟨hpf, hpc⟩ := hpred_le3_other hx.1 hx.2
    have hfin3 : ({1, x - 1, x + 1} : Set ℕ).Finite := by simp
    have hcard3 : ({1, x - 1, x + 1} : Set ℕ).ncard ≤ 3 := by
      have := Set.ncard_insert_le 1 {x - 1, x + 1}
      have := Set.ncard_insert_le (x - 1) {x + 1}
      simp at *; omega
    exact ⟨hpf, hpc, hfin3.subset (hsucc_sub_other hx.1 hx.2),
      (Set.ncard_le_ncard (hsucc_sub_other hx.1 hx.2) hfin3).trans hcard3⟩
  have hAB : IsAlmostBoundedWith R n := hAB3.mono hn
  have hstar0 : HasStarStar R 0 := by
    refine ⟨fun u v hu hv ↦ ?_, Or.inl fun h00 ↦ by simp [R, infInDegreeFanRel] at h00⟩
    rw [hsucc0, Set.mem_ofPred_eq] at hu hv
    by_cases huv : u ≤ v
    · refine ⟨v - u, fun i ↦ u + i.1, by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        have hlast : (Fin.last (v - u)).1 = v - u := Fin.val_last (v - u)
        omega
      · rw [hsucc0, Set.mem_ofPred_eq]; dsimp only; omega
      · simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
        omega
    · refine ⟨u - v, fun i ↦ u - i.1, by simp, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        have hlast : (Fin.last (u - v)).1 = u - v := Fin.val_last (u - v)
        omega
      · rw [hsucc0, Set.mem_ofPred_eq]; dsimp only; omega
      · simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
        omega
  have hstar_out : ∀ x : ℕ, (R.succ x).Infinite → HasStarStar R x := by
    intro x hx_inf
    by_cases hx0 : x = 0
    · exact hx0 ▸ hstar0
    · by_cases hx1 : x = 1
      · subst hx1; exact False.elim (hx_inf hsucc1_fin)
      · exact False.elim (hx_inf (Set.Finite.subset (by simp) (hsucc_sub_other hx0 hx1)))
  have hinter : ∀ v ∈ R.succ 0, (R.succ 0 ∩ R.succ v).Finite := by
    intro v hv
    rw [hsucc0, Set.mem_ofPred_eq] at hv
    exact ((Set.Finite.subset (by simp) (hsucc_sub_other (by omega) (by omega)))).subset
      Set.inter_subset_right
  have hdisj : Disjoint (R.succ 0) (R.pred {0}) := by
    rw [Set.disjoint_left]
    rintro x _ ⟨z, hz, hxz⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq] at hxz
    omega
  have hnot_alt1 : ∃ V_alt : ℕ → Set ℕ, ¬ (altFormula n).Satisfies R V_alt 1 := by
    by_contra hall
    push Not at hall
    refine (altFormula_local_correspondence R 1 n).mp hall
      ⟨⟨fun i ↦ i.1 + 2, fun i j hij ↦ Fin.ext (by dsimp at hij; omega)⟩, fun i ↦ ?_⟩
    change (1, i.1 + 2) ∈ infInDegreeFanRel n
    have := i.2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  have hnot_corr1 : ¬ HasPhiCorrespondent R 1 := by
    intro hcorr
    have h2_mem : (2 : ℕ) ∈ R.succ 1 := by
      change (1, 2) ∈ infInDegreeFanRel n
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
    have h3_mem : (3 : ℕ) ∈ R.succ 1 := by
      change (1, 3) ∈ infInDegreeFanRel n
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
    have hwalk2 : ∀ z : ℕ, WalkInSucc R 1 2 z → z = 2 := by
      rintro z ⟨m, f, hf0, hfm, _, hf_step⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hfm.symm.trans hf0
      · have hstep0 : (f 0, f ⟨1, Nat.succ_lt_succ hm_pos⟩) ∈ R := hf_step ⟨0, hm_pos⟩
        rw [hf0] at hstep0
        simp only [R, infInDegreeFanRel, Set.mem_ofPred_eq] at hstep0
        omega
    rcases hcorr 2 h2_mem with hw1 | hall
    · have := hwalk2 1 hw1; omega
    · have := hwalk2 3 (hall 3 h3_mem); omega
  have hnot_phi1 : ∃ V_φ : ℕ → Set ℕ, ¬ (nonFOFormula n).Satisfies R V_φ 1 := by
    by_contra hall
    push Not at hall
    exact hnot_corr1 ((phi_local_correspondence_iff R 1 n).mpr hall)
  have hnot_base : ((altFormula n).or (nonFOFormula n)) ∉ ModalFormula.frameLogic ℕ R := by
    intro hvalid
    obtain ⟨V_alt, hV_alt⟩ := hnot_alt1
    obtain ⟨V_φ, hV_φ⟩ := hnot_phi1
    let V : ℕ → Set ℕ := fun k ↦ if k ≤ n then V_alt k else V_φ k
    have hsat_V := hvalid V 1
    rw [ModalFormula.satisfies_or] at hsat_V
    rcases hsat_V with halt | hphi
    · apply hV_alt
      refine ((altFormula n).satisfies_congr_varsSet fun k hk ↦ ?_).mp halt
      have hle : k ≤ n := Set.mem_Iic.mp (varsSet_altFormula_subset n hk)
      simp [V, hle]
    · apply hV_φ
      refine ((nonFOFormula n).satisfies_congr_varsSet fun k hk ↦ ?_).mp hphi
      have hmem := varsSet_nonFOFormula_subset n hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hgt : ¬ k ≤ n := by omega
      simp [V, hgt]
  exact ⟨hAB, isBoundedWith_boundedPart hAB, hstar_out, ⟨0, hsucc0_inf, hinter, hdisj⟩, hnot_base⟩

/-- Refutation of the unguarded first half of Example 2.11, Claim 2 (`main.tex:799-804`):
assuming $(\ast\ast)$ only at nodes of infinite out-degree (rather than all of `infDegreeNodes R`)
does not imply $\mathcal{A} \Vdash \mathsf{Alt}_n \lor \varphi$, even when
`Disjoint (R.succ w) (R.pred {w})` holds. -/
theorem not_claim_alt_or_phi_base_of_infOutDegree_only :
    ¬ ∀ (A : Type) (R : SetRel A A) (n : ℕ),
      IsAlmostBoundedWith R n →
      (∀ x : A, (R.succ x).Infinite → HasStarStar R x) →
      (∃ w : A, (R.succ w).Infinite ∧
        (∀ v ∈ R.succ w, (R.succ w ∩ R.succ v).Finite) ∧
        Disjoint (R.succ w) (R.pred {w})) →
      ((altFormula n).or (nonFOFormula n)) ∈ ModalFormula.frameLogic ℕ R := by
  intro hall
  obtain ⟨hAB, _, hstar_out, hw, hnot_base⟩ :=
    claim_alt_or_phi_base_counterexample_infOutDegree_only (le_refl 3)
  exact hnot_base (hall ℕ (infInDegreeFanRel 3) 3 hAB hstar_out hw)

end NonPreservation

end Papers.arxiv_2502_09451
