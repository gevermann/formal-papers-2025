module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_14749.CLKIDSubstApp
public import Papers.arxiv_2510_14749.GadgetSplice
public import Papers.arxiv_2510_14749.Truncate
import TauCeti.ModelTheory.Term.Substitution

/-!
# Elimination of Composite Substitutions and Admissibility in `CLKID^ω` (Lemma 1, Theorems 2–4)

This module formalizes Section 3.1 (`main.tex:503-545`), the culmination of Section 3.2
(`main.tex:902-912`), and Theorem 4 of Section 4 (`main.tex:954-959`) of Kenji Saotome and
Koji Nakazawa, *Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`):

* **Telescoping substitutions** (`teleSubst`): decomposes any substitution `θ` on `e.fv` into
  an atomic renaming `σ₀` followed by single-variable `(=L)` steps `σ_j ↦ σ_{j+1}`.
* **Lemma 1** (`elim_composite_subst`, `lemm: prplus to prvar`, `main.tex:505-537`): every
  `CLKID^ω` proof yields a `CLKID^ω` proof of the same sequent whose `(Subst)` rules are all
  atomic.
* **Theorem 2** (`subst_admissible_clkid`, `thm: adm subst in CSL`, `main.tex:903-906`):
  admissibility of `(Subst)` in `CLKID^ω`.
* **Theorem 3** (`atomic_subst_admissible_clkid_rules`, `main.tex:909-911`): every atomic
  `CLKID^ω` proof yields a `(Subst)`-free `CLKID^ω` proof using only rules already present.
* **Theorem 4** (`atomic_subst_admissible_clkid_cutFree`, `thm: adm subst in LK`,
  `main.tex:956-959`): admissibility of atomic `(Subst)` in cut-free `CLKID^ω` (`CLKID_-`).
-/

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term)

public section

universe u v w z

/-! ### Telescoping Substitutions for `FOL_ID` -/

section Telescoping

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z} [DecidableEq Var]

/-- Look up the first index of `v` in `xs`, mapping `xs[m]` to `θ v` for `m < j` and to
`.var (ys m)` for `m ≥ j`, leaving variables outside `xs` unchanged. -/
noncomputable def teleSubst (xs : List Var) (ys : Fin xs.length → Var)
    (θ : Subst S.funcLang Var) (j : ℕ) : Subst S.funcLang Var :=
  Subst.mk
    (fun v =>
      match xs.finIdxOf? v with
      | some m => if m.val < j then θ v else .var (ys m)
      | none => .var v)
    (by
      refine xs.toFinset.finite_toSet.subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset] at hv ⊢
      by_contra hnot
      have hnone : xs.finIdxOf? v = none := List.finIdxOf?_eq_none_iff.mpr hnot
      simp [hnone] at hv)

theorem teleSubst_apply_getElem {xs : List Var} (hnodup : xs.Nodup) (ys : Fin xs.length → Var)
    (θ : Subst S.funcLang Var) (j : ℕ) (m : Fin xs.length) :
    teleSubst xs ys θ j xs[m.val] = if m.val < j then θ xs[m.val] else .var (ys m) := by
  have hidx : xs.finIdxOf? xs[m.val] = some m := by
    rw [List.finIdxOf?_eq_some_iff]
    refine ⟨rfl, ?_⟩
    intro k hk hEq
    have hkeq : k = m := Fin.ext ((hnodup.getElem_inj_iff (i := k.val) (j := m.val)).mp hEq)
    exact absurd hkeq (Fin.ne_of_lt hk)
  change (match xs.finIdxOf? xs[m.val] with | some m' => _ | none => _) = _
  rw [hidx]

theorem teleSubst_apply_not_mem {xs : List Var} (ys : Fin xs.length → Var)
    (θ : Subst S.funcLang Var) (j : ℕ) {v : Var} (hv : v ∉ xs) :
    teleSubst xs ys θ j v = .var v := by
  have hnone : xs.finIdxOf? v = none := List.finIdxOf?_eq_none_iff.mpr hv
  change (match xs.finIdxOf? v with | some _ => _ | none => _) = _
  rw [hnone]

theorem teleSubst_zero_isAtomic (xs : List Var) (ys : Fin xs.length → Var)
    (θ : Subst S.funcLang Var) : (teleSubst xs ys θ 0).IsAtomic := by
  rw [Subst.isAtomic_iff_dom]
  intro v _
  change TermIsAtomic (match xs.finIdxOf? v with | some m => _ | none => _)
  cases xs.finIdxOf? v with
  | none => exact termIsAtomic_var v
  | some m =>
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact termIsAtomic_var (ys m)

theorem teleSubst_length_eq {xs : List Var} (hnodup : xs.Nodup) (ys : Fin xs.length → Var)
    (θ : Subst S.funcLang Var) {v : Var} (hv : v ∈ xs) :
    teleSubst xs ys θ xs.length v = θ v := by
  rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
  rw [teleSubst_apply_getElem hnodup ys θ xs.length ⟨idx, hidx⟩]
  simp only [hidx, ↓reduceIte]

/-- Single telescoping step with `swapSubst yj zj tj (.var yj)` (used by `CLKID^ω` `(=L)`). -/
theorem teleSubst_step_swap {xs : List Var} (hnodup : xs.Nodup)
    (ys zs : Fin xs.length → Var) (hy_inj : Function.Injective ys)
    (θ : Subst S.funcLang Var)
    (hy_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, ys i ∉ (θ w).varFinset)
    (hz_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, zs i ∉ (θ w).varFinset)
    (hyz_disj : ∀ i k : Fin xs.length, ys i ≠ zs k)
    (j : Fin xs.length) {v : Var} (hv : v ∈ xs) :
    let yj := ys j
    let zj := zs j
    let tj := θ xs[j.val]
    (teleSubst xs ys θ j.val v).subst (swapSubst yj zj tj (.var yj)) =
      teleSubst xs ys θ (j.val + 1) v ∧
    (teleSubst xs ys θ j.val v).subst (swapSubst yj zj (.var yj) tj) =
      teleSubst xs ys θ j.val v := by
  rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
  have hyz : ys j ≠ zs j := hyz_disj j j
  rw [teleSubst_apply_getElem hnodup ys θ j.val ⟨m, hm⟩,
    teleSubst_apply_getElem hnodup ys θ (j.val + 1) ⟨m, hm⟩]
  by_cases hmj : m < j.val
  · have hmj1 : m < j.val + 1 := by omega
    simp only [hmj, hmj1, ↓reduceIte]
    constructor
    · rw [subst_congr_varFinset (σ₂ := Term.var), Term.subst_var]
      intro w hw
      have hwy : w ≠ ys j := fun h => hy_avoid j xs[m] hv (h ▸ hw)
      have hwz : w ≠ zs j := fun h => hz_avoid j xs[m] hv (h ▸ hw)
      exact swapSubst_apply_other hwy hwz _ _
    · rw [subst_congr_varFinset (σ₂ := Term.var), Term.subst_var]
      intro w hw
      have hwy : w ≠ ys j := fun h => hy_avoid j xs[m] hv (h ▸ hw)
      have hwz : w ≠ zs j := fun h => hz_avoid j xs[m] hv (h ▸ hw)
      exact swapSubst_apply_other hwy hwz _ _
  · by_cases hmeq : m = j.val
    · have hmj1 : m < j.val + 1 := by omega
      have hfin : (⟨m, hm⟩ : Fin xs.length) = j := Fin.ext hmeq
      simp only [hmj, hmj1, ↓reduceIte, hfin]
      simp only [Term.subst, swapSubst_apply_x hyz, hmeq, and_self]
    · have hmj1 : ¬ m < j.val + 1 := by omega
      have hne_fin : (⟨m, hm⟩ : Fin xs.length) ≠ j := fun h => hmeq (congrArg Fin.val h)
      have hne_y : ys ⟨m, hm⟩ ≠ ys j := fun h => hne_fin (hy_inj h)
      have hne_z : ys ⟨m, hm⟩ ≠ zs j := hyz_disj ⟨m, hm⟩ j
      simp only [hmj, hmj1, ↓reduceIte]
      simp only [Term.subst, swapSubst_apply_other hne_y hne_z, and_self]

/-- Reverse-oriented swap step `swapSubst zj yj (.var yj) tj` (used by `CLKID_- + (fresh L)`). -/
theorem teleSubst_step_swap_rev {xs : List Var} (hnodup : xs.Nodup)
    (ys zs : Fin xs.length → Var) (hy_inj : Function.Injective ys)
    (θ : Subst S.funcLang Var)
    (hy_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, ys i ∉ (θ w).varFinset)
    (hz_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, zs i ∉ (θ w).varFinset)
    (hyz_disj : ∀ i k : Fin xs.length, ys i ≠ zs k)
    (j : Fin xs.length) {v : Var} (hv : v ∈ xs) :
    let yj := ys j
    let zj := zs j
    let tj := θ xs[j.val]
    (teleSubst xs ys θ j.val v).subst (swapSubst zj yj (.var yj) tj) =
      teleSubst xs ys θ (j.val + 1) v ∧
    (teleSubst xs ys θ j.val v).subst (swapSubst zj yj tj (.var yj)) =
      teleSubst xs ys θ j.val v := by
  rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
  have hzy : zs j ≠ ys j := (hyz_disj j j).symm
  rw [teleSubst_apply_getElem hnodup ys θ j.val ⟨m, hm⟩,
    teleSubst_apply_getElem hnodup ys θ (j.val + 1) ⟨m, hm⟩]
  by_cases hmj : m < j.val
  · have hmj1 : m < j.val + 1 := by omega
    simp only [hmj, hmj1, ↓reduceIte]
    constructor
    · rw [subst_congr_varFinset (σ₂ := Term.var), Term.subst_var]
      intro w hw
      have hwz : w ≠ zs j := fun h => hz_avoid j xs[m] hv (h ▸ hw)
      have hwy : w ≠ ys j := fun h => hy_avoid j xs[m] hv (h ▸ hw)
      exact swapSubst_apply_other hwz hwy _ _
    · rw [subst_congr_varFinset (σ₂ := Term.var), Term.subst_var]
      intro w hw
      have hwz : w ≠ zs j := fun h => hz_avoid j xs[m] hv (h ▸ hw)
      have hwy : w ≠ ys j := fun h => hy_avoid j xs[m] hv (h ▸ hw)
      exact swapSubst_apply_other hwz hwy _ _
  · by_cases hmeq : m = j.val
    · have hmj1 : m < j.val + 1 := by omega
      have hfin : (⟨m, hm⟩ : Fin xs.length) = j := Fin.ext hmeq
      simp only [hmj, hmj1, ↓reduceIte, hfin]
      simp only [Term.subst, swapSubst_apply_y, hmeq, and_self]
    · have hmj1 : ¬ m < j.val + 1 := by omega
      have hne_fin : (⟨m, hm⟩ : Fin xs.length) ≠ j := fun h => hmeq (congrArg Fin.val h)
      have hne_y : ys ⟨m, hm⟩ ≠ ys j := fun h => hne_fin (hy_inj h)
      have hne_z : ys ⟨m, hm⟩ ≠ zs j := hyz_disj ⟨m, hm⟩ j
      simp only [hmj, hmj1, ↓reduceIte]
      simp only [Term.subst, swapSubst_apply_other hne_z hne_y, and_self]

theorem teleSubst_yj_not_mem_fv {e : Sequent S Var} {xs : List Var} (hnodup : xs.Nodup)
    (hxs : ∀ v, v ∈ xs ↔ v ∈ e.fv)
    (ys : Fin xs.length → Var) (hy_inj : Function.Injective ys)
    (θ : Subst S.funcLang Var)
    (hy_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, ys i ∉ (θ w).varFinset)
    (j : Fin xs.length) :
    ys j ∉ (e.subst (teleSubst xs ys θ (j.val + 1))).fv := by
  rw [Sequent.mem_fv_subst_iff]
  rintro ⟨v, hv, hy⟩
  rcases List.mem_iff_getElem.mp ((hxs v).mpr hv) with ⟨m, hm, rfl⟩
  rw [teleSubst_apply_getElem hnodup ys θ (j.val + 1) ⟨m, hm⟩] at hy
  by_cases hlt : m < j.val + 1
  · simp only [hlt, ↓reduceIte] at hy
    exact hy_avoid j xs[m] ((hxs _).mpr hv) hy
  · simp only [hlt, ↓reduceIte] at hy
    have hEq : ys j = ys ⟨m, hm⟩ := by simpa [Term.varFinset] using hy
    have hfin := hy_inj hEq
    have hval : j.val = m := congrArg Fin.val hfin
    omega

end Telescoping

/-! ### Lemma 1 (`elim_composite_subst`) and Theorems 2–4 for `CLKID^ω` -/

section CLKIDCompositeElim

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Locally nameless body `t = #0` of the existential witness `∃ w. t = w`. -/
private def exEqBody (t : S.funcLang.Term Var) : BoundedFormula S Var 1 :=
  .eq (t.relabel Sum.inl) (.var (.inr 0))

private theorem exEqBody_instantiate (t u : S.funcLang.Term Var) :
    (exEqBody (S := S) t).instantiate u = Formula.eqTerm t u := by
  unfold exEqBody
  rw [BoundedFormula.instantiate_eq, instBoundTerm_relabel_inl, BoundedFormula.eqTerm_eq_eq]
  rfl

variable [DecidableEq Var]

private theorem exEq_fv (t : S.funcLang.Term Var) :
    (BoundedFormula.ex (exEqBody (S := S) t)).fv = t.varFinset := by
  rw [BoundedFormula.fv_ex, exEqBody, BoundedFormula.fv_eq, boundTermFV_relabel_inl]
  simp

/-- Single-variable micro-gadget in `CLKID^ω` bridging `e₁ = e₀[y ↦ t]` to `e₀` via
`(Cut)` on `∃ w. t = w`, closed left branch `(∃R t) + (=R t)`, and right spine `(∃L y) + (=L)`. -/
private noncomputable def clkidSingleVarGadget (Φ : IndDefSet S)
    (e₀ e₁ : Sequent S Var) (y z : Var) (t : S.funcLang.Term Var)
    (hyz : y ≠ z) (hy_t : y ∉ t.varFinset) (hy_e1 : y ∉ e₁.fv) (hz_e0 : z ∉ e₀.fv)
    (hswap1 : e₀.subst (swapSubst y z t (.var y)) = e₁) :
    BridgeGadget (clkidSystem Φ) e₁ e₀ (fun a => a.subst (swapSubst y z t (.var y))) := by
  classical
  have hswap0_id : ∀ v ∈ e₀.fv, swapSubst y z (.var y) t v = .var v := by
    intro v hv
    have hvz : v ≠ z := fun h => hz_e0 (h ▸ hv)
    by_cases hvy : v = y
    · rw [hvy]; exact swapSubst_apply_x hyz (.var y) t
    · exact swapSubst_apply_other hvy hvz (.var y) t
  have hswap0 : e₀.subst (swapSubst y z (.var y) t) = e₀ := by
    rw [Sequent.subst_congr e₀ (θ₂ := Subst.id)
        (fun v hv => by rw [hswap0_id v hv, Subst.id_apply]),
      Sequent.subst_id]
  let exφ : Formula S Var := .ex (exEqBody t)
  let eqφ : Formula S Var := Formula.eqTerm t (.var y)
  let eqtt : Formula S Var := Formula.eqTerm t t
  let s0 : Sequent S Var := ⟨e₁.ant, insert exφ e₁.suc⟩
  let s00 : Sequent S Var := ⟨e₁.ant, insert eqtt (insert exφ e₁.suc)⟩
  let s1 : Sequent S Var := ⟨insert exφ e₁.ant, e₁.suc⟩
  let s10 : Sequent S Var := ⟨insert eqφ e₁.ant, e₁.suc⟩
  refine
    { nodes := {[], [0], [0, 0], [1], [1, 0], [1, 0, 0]}
      root_mem := by simp
      parent_mem := fun p i hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with h | h | h | h | h | h
        · cases p <;> simp at h
        · have : p = [] := by
            cases p with
            | nil => rfl
            | cons _ p' =>
              simp only [List.cons_append, List.cons.injEq] at h
              cases p' <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a p' =>
              cases p' with
              | nil => simp at h; simp [h.1]
              | cons _ p'' =>
                simp only [List.cons_append, List.cons.injEq] at h
                cases p'' <;> simp at h
          simp [this]
        · have : p = [] := by
            cases p with
            | nil => rfl
            | cons _ p' =>
              simp only [List.cons_append, List.cons.injEq] at h
              cases p' <;> simp at h
          simp [this]
        · have : p = [1] := by
            cases p with
            | nil => simp at h
            | cons a p' =>
              cases p' with
              | nil => simp at h; simp [h.1]
              | cons _ p'' =>
                simp only [List.cons_append, List.cons.injEq] at h
                cases p'' <;> simp at h
          simp [this]
        · have : p = [1, 0] := by
            cases p with
            | nil => simp at h
            | cons a p' =>
              cases p' with
              | nil => simp at h
              | cons b p'' =>
                cases p'' with
                | nil => simp at h; simp [h.1, h.2.1]
                | cons _ p''' =>
                  simp only [List.cons_append, List.cons.injEq] at h
                  cases p''' <;> simp at h
          simp [this]
      seq := fun p =>
        match p with
        | [] => e₁
        | [0] => s0
        | [0, 0] => s00
        | [1] => s1
        | [1, 0] => s10
        | _ => e₀
      rule := fun p =>
        match p with
        | [] => .cut exφ
        | [0] => .exR e₁.ant (insert exφ e₁.suc) (exEqBody t) t
        | [0, 0] => .eqR t
        | [1] => .exL e₁.ant e₁.suc (exEqBody t) y
        | _ => .eqL e₀.ant e₀.suc y z t (.var y)
      arity := fun p =>
        match p with
        | [] => 2
        | [0] => 1
        | [0, 0] => 0
        | [1] => 1
        | [1, 0] => 1
        | _ => 0
      exit := [1, 0, 0]
      exit_mem := by simp
      exit_ne_nil := by decide
      child_mem := fun p hp hne i => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [List.nil_append, Finset.mem_insert, Finset.mem_singleton, List.cons_ne_self,
            false_or, List.cons.injEq, and_true]
          omega
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · exact absurd rfl hne
      exit_no_child := fun i h => by simp at h
      rule_valid := fun p hp hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, rfl⟩
        · refine ⟨rfl, ?_, ?_⟩
          · change s0 = _; ext χ <;> simp [s0, exφ]
          · change s00 = _
            dsimp only [s00, eqtt]
            rw [exEqBody_instantiate]
        · exact ⟨rfl, Finset.mem_insert_self _ _⟩
        · refine ⟨rfl, rfl, ?_, ?_⟩
          · dsimp only [s1]
            change y ∉ (⟨insert exφ e₁.ant, e₁.suc⟩ : Sequent S Var).fv
            rw [Sequent.mem_fv_iff]
            rintro (⟨φ, hφ, hyφ⟩ | ⟨ψ, hψ, hyψ⟩)
            · rcases Finset.mem_insert.mp hφ with rfl | hφ'
              · rw [exEq_fv] at hyφ; exact hy_t hyφ
              · exact hy_e1 ((Sequent.mem_fv_iff e₁ y).mpr (Or.inl ⟨φ, hφ', hyφ⟩))
            · exact hy_e1 ((Sequent.mem_fv_iff e₁ y).mpr (Or.inr ⟨ψ, hψ, hyψ⟩))
          · change s10 = _
            dsimp only [s10, eqφ]
            rw [exEqBody_instantiate]
        · refine ⟨rfl, hyz, ?_, ?_⟩
          · have h1ant : e₀.ant.image (·.subst (swapSubst y z t (.var y))) = e₁.ant := by
              rw [← Sequent.subst_ant, hswap1]
            have h1suc : e₀.suc.image (·.subst (swapSubst y z t (.var y))) = e₁.suc := by
              rw [← Sequent.subst_suc, hswap1]
            change s10 = _
            dsimp only [s10, eqφ]
            rw [h1ant, h1suc]
          · have h0ant : e₀.ant.image (·.subst (swapSubst y z (.var y) t)) = e₀.ant := by
              rw [← Sequent.subst_ant, hswap0]
            have h0suc : e₀.suc.image (·.subst (swapSubst y z (.var y) t)) = e₀.suc := by
              rw [← Sequent.subst_suc, hswap0]
            change e₀ = _
            rw [h0ant, h0suc]
        · exact absurd rfl hne
      root_seq := rfl
      exit_seq := rfl
      all_atomic := fun p hp hne σ hσ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · have h : none = some σ := hσ; cases h
        · have h : none = some σ := hσ; cases h
        · have h : none = some σ := hσ; cases h
        · have h : none = some σ := hσ; cases h
        · have h : none = some σ := hσ; cases h
        · exact absurd rfl hne
      spine_trace := fun (a : IndAtom S Var) (ha : a ∈ e₀.antIndAtoms) => by
        let a₁ : IndAtom S Var := a.subst (swapSubst y z t (.var y))
        have ha₁_e1 : a₁ ∈ e₁.antIndAtoms := by
          rw [← hswap1]
          exact Sequent.subst_antIndAtoms_mem ha _
        have ha₁_s1 : a₁ ∈ s1.antIndAtoms := by
          rw [Sequent.mem_antIndAtoms_iff] at ha₁_e1 ⊢
          exact Finset.mem_insert_of_mem ha₁_e1
        have ha₁_s10 : a₁ ∈ s10.antIndAtoms := by
          rw [Sequent.mem_antIndAtoms_iff] at ha₁_e1 ⊢
          exact Finset.mem_insert_of_mem ha₁_e1
        have ha0_eq : a.subst (swapSubst y z (.var y) t) = a := by
          rw [IndAtom.subst_congr a (θ₂ := Subst.id), IndAtom.subst_id]
          intro v hv
          have hv_e0 : v ∈ e₀.fv := (Sequent.mem_fv_iff e₀ v).mpr
            (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
              by rwa [BoundedFormula.ofIndAtom_fv]⟩)
          rw [hswap0_id v hv_e0, Subst.id_apply]
        refine ⟨fun k => if k.val < 3 then a₁ else a, rfl, rfl, ?_⟩
        intro k
        match k with
        | ⟨0, _⟩ =>
          refine ⟨by simp, ?_⟩
          exact ⟨rfl, rfl, ha₁_e1, ha₁_s1⟩
        | ⟨1, _⟩ =>
          refine ⟨by simp, ?_⟩
          exact ⟨rfl, rfl, ha₁_s1, ha₁_s10⟩
        | ⟨2, _⟩ =>
          refine ⟨by simp, ?_⟩
          exact ⟨rfl, a, (Sequent.mem_antIndAtoms_iff _ _).mp ha, rfl, ha0_eq.symm, ha₁_s10, ha⟩
        | ⟨_ + 3, hk⟩ => exfalso; simp only [List.length_cons, List.length_nil] at hk; omega }

/-- Build a full `CLKID^ω` gadget replacing any substitution `θ` on `e` by `(Cut)`, `(∃R)`,
`(=R)`, `(∃L)`, `(=L)`, and a single atomic `(Subst)`. -/
private theorem exists_clkid_composite_gadget [Infinite Var] (Φ : IndDefSet S)
    (e : Sequent S Var) (θ : Subst S.funcLang Var) :
    ∃ G : BridgeGadget (clkidSystem Φ) (e.subst θ) e (fun a => a.subst θ),
      ∀ g ∈ G.nodes, g ≠ G.exit → (clkidSystem Φ).ruleKind (G.rule g) ∈ Set.univ := by
  classical
  let xs : List Var := e.fv.toList
  have hnodup : xs.Nodup := Finset.nodup_toList e.fv
  have hxs : ∀ v, v ∈ xs ↔ v ∈ e.fv := fun v => Finset.mem_toList
  let avoid : Finset Var := e.fv ∪ e.fv.biUnion fun w => (θ w).varFinset
  obtain ⟨fresh, hfresh_inj, hfresh_avoid⟩ := exists_fresh_fin avoid (xs.length + xs.length)
  let ys : Fin xs.length → Var := fun i => fresh ⟨i.val, by omega⟩
  let zs : Fin xs.length → Var := fun i => fresh ⟨xs.length + i.val, by omega⟩
  have hy_inj : Function.Injective ys := fun i j h => by
    have := congrArg Fin.val (hfresh_inj h)
    exact Fin.ext this
  have hy_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, ys i ∉ (θ w).varFinset := by
    intro i w hw hmem
    exact hfresh_avoid ⟨i.val, by omega⟩
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, (hxs w).mp hw, hmem⟩))
  have hz_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, zs i ∉ (θ w).varFinset := by
    intro i w hw hmem
    exact hfresh_avoid ⟨xs.length + i.val, by omega⟩
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, (hxs w).mp hw, hmem⟩))
  have hyz_disj : ∀ i k : Fin xs.length, ys i ≠ zs k := by
    intro i k h
    have hval : i.val = xs.length + k.val := congrArg Fin.val (hfresh_inj h)
    have := i.isLt
    omega
  have hz_not_fv : ∀ (j : Fin xs.length) (k : ℕ),
      zs j ∉ (e.subst (teleSubst xs ys θ k)).fv := by
    intro j k
    rw [Sequent.mem_fv_subst_iff]
    rintro ⟨v, hv, hzv⟩
    rcases List.mem_iff_getElem.mp ((hxs v).mpr hv) with ⟨m, hm, rfl⟩
    rw [teleSubst_apply_getElem hnodup ys θ k ⟨m, hm⟩] at hzv
    by_cases hlt : m < k
    · simp only [hlt, ↓reduceIte] at hzv
      exact hz_avoid j xs[m] ((hxs _).mpr hv) hzv
    · simp only [hlt, ↓reduceIte] at hzv
      have hEq : zs j = ys ⟨m, hm⟩ := by simpa [Term.varFinset] using hzv
      exact hyz_disj ⟨m, hm⟩ j hEq.symm
  -- Build gadgets for `teleSubst xs ys θ k` by induction on `k ≤ xs.length`.
  have hbuild : ∀ k ≤ xs.length,
      Nonempty (BridgeGadget (clkidSystem Φ)
        (e.subst (teleSubst xs ys θ k)) e (fun a => a.subst (teleSubst xs ys θ k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨BridgeGadget.ofAtomic (S := clkidSystem Φ) e (teleSubst xs ys θ 0)
        (teleSubst_zero_isAtomic xs ys θ)⟩
    | succ k ih =>
      intro hk
      obtain ⟨G_k⟩ := ih (by omega)
      let j : Fin xs.length := ⟨k, by omega⟩
      let yj := ys j
      let zj := zs j
      let tj := θ xs[j.val]
      have hstep_v : ∀ v ∈ e.fv,
          (teleSubst xs ys θ k v).subst (swapSubst yj zj tj (.var yj)) =
            teleSubst xs ys θ (k + 1) v := fun v hv =>
        (teleSubst_step_swap hnodup ys zs hy_inj θ hy_avoid hz_avoid hyz_disj j
          ((hxs v).mpr hv)).1
      have hswap1 : (e.subst (teleSubst xs ys θ k)).subst (swapSubst yj zj tj (.var yj)) =
          e.subst (teleSubst xs ys θ (k + 1)) := by
        rw [Sequent.subst_comp]
        exact Sequent.subst_congr e fun v hv => by rw [Subst.comp_apply]; exact hstep_v v hv
      let G_step := clkidSingleVarGadget Φ (e.subst (teleSubst xs ys θ k))
        (e.subst (teleSubst xs ys θ (k + 1))) yj zj tj
        (hyz_disj j j) (hy_avoid j xs[j.val] (List.getElem_mem j.isLt))
        (teleSubst_yj_not_mem_fv hnodup hxs ys hy_inj θ hy_avoid j)
        (hz_not_fv j k) hswap1
      let G_raw := G_step.trans G_k (fun a ha => Sequent.subst_antIndAtoms_mem ha _)
      refine ⟨G_raw.congr rfl rfl ?_⟩
      intro (a : IndAtom S Var) (ha : a ∈ e.antIndAtoms)
      change (a.subst (teleSubst xs ys θ k)).subst (swapSubst yj zj tj (.var yj)) =
        a.subst (teleSubst xs ys θ (k + 1))
      rw [IndAtom.subst_comp]
      apply IndAtom.subst_congr
      intro v hv
      have hv_e : v ∈ e.fv := (Sequent.mem_fv_iff e v).mpr
        (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
          by rwa [BoundedFormula.ofIndAtom_fv]⟩)
      rw [Subst.comp_apply]
      exact hstep_v v hv_e
  obtain ⟨G_full⟩ := hbuild xs.length (le_refl _)
  have hconcl_eq : e.subst (teleSubst xs ys θ xs.length) = e.subst θ :=
    Sequent.subst_congr e fun v hv => teleSubst_length_eq hnodup ys θ ((hxs v).mpr hv)
  refine ⟨G_full.congr hconcl_eq rfl ?_, fun _ _ _ => trivial⟩
  intro (a : IndAtom S Var) (ha : a ∈ e.antIndAtoms)
  apply IndAtom.subst_congr
  intro v hv
  have hv_e : v ∈ e.fv := (Sequent.mem_fv_iff e v).mpr
    (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
      by rwa [BoundedFormula.ofIndAtom_fv]⟩)
  exact teleSubst_length_eq hnodup ys θ ((hxs v).mpr hv_e)

/-- **Lemma 1 (From `Pr^+` to `Pr^var`, `lemm: prplus to prvar`, `main.tex:505-537`)**:
Every `CLKID^ω` proof `P` yields a `CLKID^ω` proof `Q` of the same sequent whose `(Subst)` rules
are all atomic. -/
theorem elim_composite_subst [Infinite Var] (Φ : IndDefSet S)
    (P : CyclicProof (clkidSystem (Var := Var) Φ)) :
    ∃ Q : CyclicProof (clkidSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧ Q.pre.AllSubstAtomic := by
  rcases elim_composite_subst_of_gadgets (clkidSystem Φ) Set.univ
      (fun e θ _ => exists_clkid_composite_gadget Φ e θ) P with ⟨Q, hconcl, hAt, _⟩
  exact ⟨Q, hconcl, hAt⟩

/-- **Theorem 2 (Admissibility of substitution rules in `CLKID^ω`, `thm: adm subst in CSL`,
`main.tex:903-906`)**: If a sequent `e` is provable in `CLKID^ω`, then it is provable in
`CLKID^ω` without the `(Subst)` rule. -/
theorem subst_admissible_clkid [Infinite Var] (Φ : IndDefSet S)
    (P : CyclicProof (clkidSystem (Var := Var) Φ)) :
    ∃ Q : CyclicProof (clkidSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧ Q.pre.IsSubstFree := by
  rcases elim_composite_subst Φ P with ⟨P_var, hconcl1, hAt⟩
  rcases atomic_subst_admissible_rules (clkid_satisfiesSubstApp Φ) P_var hAt with
    ⟨Q, hconcl2, hfree, _⟩
  exact ⟨Q, hconcl2.trans hconcl1, hfree⟩

/-- **Theorem 3 (Rule-preserving admissibility of atomic `(Subst)` in `CLKID^ω`,
`main.tex:909-911`)**: If `P` is a `CLKID^ω` proof whose `(Subst)` rules are all atomic, then
there is a `(Subst)`-free `CLKID^ω` proof of the same sequent using only rule kinds already
present in `P`. -/
theorem atomic_subst_admissible_clkid_rules [Infinite Var] (Φ : IndDefSet S)
    (P : CyclicProof (clkidSystem (Var := Var) Φ)) (hAt : P.pre.AllSubstAtomic) :
    ∃ Q : CyclicProof (clkidSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.IsSubstFree ∧
      Q.pre.usedRules ⊆ P.pre.usedRules :=
  atomic_subst_admissible_rules (clkid_satisfiesSubstApp Φ) P hAt

/-- **Theorem 4 (Admissibility of atomic substitution rules in `CLKID_-`, `thm: adm subst in LK`,
`main.tex:956-959`)**: If `P` is a cut-free `CLKID^ω` (`CLKID_-`) proof whose `(Subst)` rules are
all atomic, then there is a `(Subst)`-free cut-free `CLKID^ω` proof of the same sequent using only
rule kinds already present in `P`. -/
theorem atomic_subst_admissible_clkid_cutFree [Infinite Var] (Φ : IndDefSet S)
    (P : CyclicProof (clkidSystem (Var := Var) Φ)) (hAt : P.pre.AllSubstAtomic)
    (hCutFree : CLKIDRuleKind.cut ∉ P.pre.usedRules) :
    ∃ Q : CyclicProof (clkidSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.IsSubstFree ∧
      CLKIDRuleKind.cut ∉ Q.pre.usedRules ∧
      Q.pre.usedRules ⊆ P.pre.usedRules := by
  rcases atomic_subst_admissible_clkid_rules Φ P hAt with ⟨Q, hconcl, hfree, hsub⟩
  exact ⟨Q, hconcl, hfree, fun h => hCutFree (hsub h), hsub⟩

end CLKIDCompositeElim

end

end Papers.arxiv_2510_14749
