module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.DefEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Metatheory of Judgemental Equality for PSTT (Equivariance and Functionality)

This module proves renaming equivariance of judgemental equality, Proposition 4
(Functionality, `main.tex:282-289`), locally nameless binding helpers for commuting
substitution, and compiling syntactic witnesses for source typos at `main.tex:304` and
`main.tex:516`.

## Main results

- `DefEq.rename`: equivariance of judgemental equality under bijective variable renamings.
- `DefEq.functionality` and `DefEq.functionality_mid`: Proposition 4 (`main.tex:282-289`).
- `not_hasType_literal_prop5_letUnit`: witness for the typo in Proposition 5 (`main.tex:304`).
- `not_hasType_box_var_zero` and `hasType_unit_to_box_unit`: witness and repair for
  `main.tex:516`.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

/-! ### Context-splitting and locally nameless helpers -/

/-- Splitting a shifted context `shiftCtx d Γ` around an entry `(x, e, A)`. -/
lemma split_shiftCtx {d e : ℤ} {x : Var} {A : Ty chip} {Γ Δ₁ Δ₂ : Ctx chip}
    (h : shiftCtx d Γ = Δ₁ ++ (x, e, A) :: Δ₂) :
    ∃ Γ₁ Γ₂, Γ = Γ₁ ++ (x, e - d, A) :: Γ₂ ∧ shiftCtx d Γ₁ = Δ₁ ∧ shiftCtx d Γ₂ = Δ₂ := by
  have hlen : Δ₁.length < Γ.length := by
    have := congrArg List.length h
    simp only [length_shiftCtx, List.length_append, List.length_cons] at this
    omega
  have htake : shiftCtx d (Γ.take Δ₁.length) = Δ₁ := by
    have h1 := congrArg (List.take Δ₁.length) h
    rw [shiftCtx_take]
    simpa only [List.take_left] using h1
  have hdrop : shiftCtx d (Γ.drop Δ₁.length) = (x, e, A) :: Δ₂ := by
    have h1 := congrArg (List.drop Δ₁.length) h
    rw [shiftCtx_drop]
    simpa only [List.drop_left] using h1
  cases hd : Γ.drop Δ₁.length with
  | nil => simp [hd] at hdrop
  | cons entry Γ₂ =>
    rcases entry with ⟨y, e', B⟩
    rw [hd] at hdrop
    simp only [shiftCtx_cons, List.cons.injEq, Prod.mk.injEq] at hdrop
    rcases hdrop with ⟨⟨rfl, he, rfl⟩, hΓ₂⟩
    have he' : e' = e - d := by omega
    subst he'
    refine ⟨Γ.take Δ₁.length, Γ₂, ?_, htake, hΓ₂⟩
    rw [← hd, List.take_append_drop]

/-- Splitting an appended context `Γ ++ Δ` around an entry `e`. -/
lemma split_append_entry {Γ Δ Δ₁ Δ₂ : Ctx chip} {e : CtxEntry chip}
    (h : Γ ++ Δ = Δ₁ ++ e :: Δ₂) :
    (∃ Γ₂, Γ = Δ₁ ++ e :: Γ₂ ∧ Δ₂ = Γ₂ ++ Δ) ∨
    (∃ Δ₁', Δ₁ = Γ ++ Δ₁' ∧ Δ = Δ₁' ++ e :: Δ₂) := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · exact Or.inr ⟨as, h1, h2⟩
  · cases bs with
    | nil =>
      simp only [List.append_nil] at h1
      simp only [List.nil_append] at h2
      exact Or.inr ⟨[], by simpa using h1.symm, h2.symm⟩
    | cons b bs' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      exact Or.inl ⟨bs', h1, rfl⟩

/-- Permuting a prefixed context `Θ` into slot `i₀` of `concatCtx Γs`. -/
lemma concatCtx_update_perm {n : ℕ} (Γs : Fin n → Ctx chip) (i₀ : Fin n) (Θ : Ctx chip) :
    (Θ ++ concatCtx Γs).Perm (concatCtx (Function.update Γs i₀ (Θ ++ Γs i₀))) := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    refine Fin.cases ?_ ?_ i₀
    · simp only [concatCtx_eq_flatten, List.ofFn_succ, List.flatten_cons, Function.update_self]
      have hcomp : (fun i : Fin m ↦ Function.update Γs 0 (Θ ++ Γs 0) i.succ) =
          fun i : Fin m ↦ Γs i.succ := by
        funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [hcomp, List.append_assoc]
    · intro j
      simp only [concatCtx_eq_flatten, List.ofFn_succ, List.flatten_cons,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have hcomp : (fun i : Fin m ↦ Function.update Γs j.succ (Θ ++ Γs j.succ) i.succ) =
          Function.update (fun i : Fin m ↦ Γs i.succ) j (Θ ++ Γs j.succ) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · have hne : i.succ ≠ j.succ := fun heq ↦ hi (Fin.succ_injective _ heq)
          simp [Function.update_of_ne hi, Function.update_of_ne hne]
      rw [hcomp]
      have hswap : (Θ ++ (Γs 0 ++ concatCtx fun i : Fin m ↦ Γs i.succ)).Perm
          (Γs 0 ++ (Θ ++ concatCtx fun i : Fin m ↦ Γs i.succ)) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Θ) (l₂ := Γs 0)).append_right
            (concatCtx fun i : Fin m ↦ Γs i.succ)
      exact hswap.trans ((ih (fun i ↦ Γs i.succ) j).append_left (Γs 0))

lemma notMem_ctxVars_renameCtx (σ : Equiv.Perm Var) {x : Var} {Γ : Ctx chip}
    (hx : x ∉ ctxVars Γ) : σ x ∉ ctxVars (renameCtx σ Γ) := by
  rw [ctxVars_renameCtx, List.mem_map]
  rintro ⟨z, hz, heq⟩
  exact hx (σ.injective heq ▸ hz)

lemma rename_update {α : Type*} [DecidableEq α] (σ : Equiv.Perm Var)
    (ts : α → Term chip) (i₀ : α) (u : Term chip) :
    (fun i ↦ Term.rename σ (Function.update ts i₀ u i)) =
      Function.update (fun i ↦ Term.rename σ (ts i)) i₀ (Term.rename σ u) := by
  funext i
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [Function.update_of_ne hi]

namespace Term

lemma closeRec_openRec_fvar_ne {k j : ℕ} (hkj : k ≠ j) {x y : Var} (hxy : x ≠ y)
    (t : Term chip) :
    closeRec k x (openRec j (.fvar y) t) = openRec j (.fvar y) (closeRec k x t) := by
  induction t generalizing k j with
  | bvar i =>
    by_cases hij : i = j
    · subst hij; simp [Ne.symm hxy]
    · simp [hij]
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx; simp [hkj]
    · simp [hzx]
  | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => simp [ih₁ hkj, ih₂ hkj]
  | gate _ _ ih => simp only [openRec_gate, closeRec_gate]; congr 1; funext i; exact ih i hkj
  | letPair _ _ ih₁ ih₂ =>
    have h2 : k + 2 ≠ j + 2 := by omega
    simp [ih₁ hkj, ih₂ h2]
  | box _ _ ih => simp [ih hkj]
  | letBox _ _ _ ih₁ ih₂ =>
    have h1 : k + 1 ≠ j + 1 := by omega
    simp [ih₁ hkj, ih₂ h1]

lemma mkLetPair_open2 {x y : Var} (hxy : x ≠ y) {s t : Term chip}
    (hx : x ∉ fvSet t) (hy : y ∉ fvSet t) :
    mkLetPair x y s (open2 t (.fvar x) (.fvar y)) = .letPair s t := by
  rw [mkLetPair_eq, open2_eq]
  have hx' : x ∉ fvSet (openRec 1 (.fvar y) t) := by
    rw [← mem_fvMultiset_iff, fvMultiset_openRec_fvar, Multiset.mem_add, not_or]
    refine ⟨by rwa [mem_fvMultiset_iff], ?_⟩
    intro hm
    exact hxy (Multiset.eq_of_mem_replicate hm)
  rw [closeRec_openRec_fvar hx', closeRec_openRec_fvar hy]

lemma mkLetBox_open1 {d : ℤ} {x : Var} {s t : Term chip} (hx : x ∉ fvSet t) :
    mkLetBox d x s (open1 t (.fvar x)) = .letBox d s t := by
  rw [mkLetBox_eq, open1_eq]
  rw [closeRec_openRec_fvar hx]

end Term

namespace DefEq

/-! ### Equivariance of judgemental equality -/

/-- Equivariance of judgemental equality under bijective variable renamings
`σ : Equiv.Perm Var`. -/
theorem rename (σ : Equiv.Perm Var) {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (h : DefEq chip Γ s t A) :
    DefEq chip (renameCtx σ Γ) (Term.rename σ s) (Term.rename σ t) A := by
  have hfv : ∀ {x : Var} {u : Term chip},
      x ∉ Term.fvSet u → σ x ∉ Term.fvSet (Term.rename σ u) :=
    fun hx ↦ Term.notMem_fvSet_rename_of_injective σ.injective hx
  have hcv : ∀ {x : Var} {Δ : Ctx chip},
      x ∉ ctxVars Δ → σ x ∉ ctxVars (renameCtx σ Δ) :=
    fun hx ↦ notMem_ctxVars_renameCtx σ hx
  have hne : ∀ {x y : Var}, x ≠ y → σ x ≠ σ y := fun hxy heq ↦ hxy (σ.injective heq)
  have hv_ren : ∀ {Δ : Ctx chip}, CtxValid Δ → CtxValid (renameCtx σ Δ) :=
    ctxValid_renameCtx_of_injective σ.injective
  induction h with
  | refl ht => exact DefEq.refl (ht.rename σ)
  | symm _ ih => exact DefEq.symm ih
  | trans _ _ ih₁ ih₂ => exact DefEq.trans ih₁ ih₂
  | exchange _ ih =>
    simpa only [renameCtx_append, renameCtx_cons] using DefEq.exchange
      (by simpa only [renameCtx_append, renameCtx_cons] using ih)
  | letUnit_cong d _ _ hv ihs iht =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.letUnit_cong d ihs iht
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | gate_cong g Γs ts₁ ts₂ _ hv ih =>
    simpa [renameCtx_concatCtx, renameCtx_shiftCtx] using
      DefEq.gate_cong g (fun i ↦ renameCtx σ (Γs i)) (fun i ↦ Term.rename σ (ts₁ i))
        (fun i ↦ Term.rename σ (ts₂ i)) ih
        (by simpa only [renameCtx_concatCtx, renameCtx_shiftCtx] using hv_ren hv)
  | pair_cong _ _ hv ihs iht =>
    simpa [renameCtx_append] using
      DefEq.pair_cong ihs iht (by simpa only [renameCtx_append] using hv_ren hv)
  | letPair_cong d x y hxy hx₁ hy₁ hx₂ hy₂ hxΔ hyΔ _ _ hv ihs iht =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.letPair_cong d (σ x) (σ y) (hne hxy) (hfv hx₁) (hfv hy₁) (hfv hx₂) (hfv hy₂)
        (hcv hxΔ) (hcv hyΔ) ihs
        (by simpa [renameCtx_cons, Term.rename_open2] using iht)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | box_cong d _ ih =>
    simpa [renameCtx_shiftCtx] using DefEq.box_cong d ih
  | letBox_cong d e x hx₁ hx₂ hxΔ _ _ hv ihs iht =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.letBox_cong d e (σ x) (hfv hx₁) (hfv hx₂) (hcv hxΔ) ihs
        (by simpa [renameCtx_cons, Term.rename_open1] using iht)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | beta_unit ht => exact DefEq.beta_unit (ht.rename σ)
  | beta_pair d x y hxy hyΓ hs ht hu hv =>
    have h1 := DefEq.beta_pair d (σ x) (σ y) (hne hxy) (hcv hyΓ) (hs.rename σ) (ht.rename σ)
      (by simpa only [renameCtx_cons] using hu.rename σ)
      (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair,
      Term.rename_subst_of_perm] using h1
  | beta_box d e x hs ht hv =>
    have h1 := DefEq.beta_box d e (σ x) (hs.rename σ)
      (by simpa only [renameCtx_cons] using ht.rename σ)
      (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox,
      Term.rename_subst_of_perm] using h1
  | eta_unit ht => exact DefEq.eta_unit (ht.rename σ)
  | eta_pair ht => exact DefEq.eta_pair (ht.rename σ)
  | eta_box d ht => exact DefEq.eta_box d (ht.rename σ)
  | comm_unit_letUnit_l c d hs ht hu hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.comm_unit_letUnit_l c d (hs.rename σ) (ht.rename σ) (hu.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_letUnit_r c d hs ht hu hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.comm_unit_letUnit_r c d (hs.rename σ) (ht.rename σ) (hu.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_gate g i₀ Γ Δs s ts c hs hts hv =>
    have h1 := DefEq.comm_unit_gate g i₀ (renameCtx σ Γ) (fun i ↦ renameCtx σ (Δs i))
      (Term.rename σ s) (fun i ↦ Term.rename σ (ts i)) c (hs.rename σ) (fun i ↦ (hts i).rename σ)
      (by simpa only [renameCtx_append, renameCtx_concatCtx, renameCtx_shiftCtx] using hv_ren hv)
    simpa [renameCtx_append, renameCtx_concatCtx, renameCtx_shiftCtx,
      rename_update] using h1
  | comm_unit_pair_l d hs ht hu hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.comm_unit_pair_l d (hs.rename σ) (ht.rename σ) (hu.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_pair_r d hs ht hu hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.comm_unit_pair_r d (hs.rename σ) (ht.rename σ) (hu.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_letPair_l c d x y hxy hs ht hu hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_unit_letPair_l c d (σ x) (σ y) (hne hxy) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_letPair_r c d x y hxy hs ht hu hxΓ hyΓ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_unit_letPair_r c d (σ x) (σ y) (hne hxy) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΓ) (hcv hyΓ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_box c d hs ht hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx] using
      DefEq.comm_unit_box c d (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_letBox_l c d e x hs ht hu hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_unit_letBox_l c d e (σ x) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_unit_letBox_r c d e x hs ht hu hxΓ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_unit_letBox_r c d e (σ x) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΓ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_letUnit_l c d x y hxy hs ht hu hxΘ hyΘ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_letUnit_l c d (σ x) (σ y) (hne hxy) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ) (hu.rename σ) (hcv hxΘ) (hcv hyΘ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_letUnit_r c d x y hxy hs ht hu hxΔ hyΔ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_letUnit_r c d (σ x) (σ y) (hne hxy) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΔ) (hcv hyΔ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_gate g i₀ Γ Δs s ts c x y hxy hs hti₀ hts hdisj hv =>
    have h1 := DefEq.comm_pair_gate g i₀ (renameCtx σ Γ) (fun i ↦ renameCtx σ (Δs i))
      (Term.rename σ s) (fun i ↦ Term.rename σ (ts i)) c (σ x) (σ y) (hne hxy)
      (hs.rename σ) (by simpa only [renameCtx_cons] using hti₀.rename σ)
      (fun i hi ↦ (hts i hi).rename σ)
      (fun i hi ↦ ⟨hcv (hdisj i hi).1, hcv (hdisj i hi).2⟩)
      (by simpa only [renameCtx_append, renameCtx_concatCtx, renameCtx_shiftCtx] using hv_ren hv)
    simpa [renameCtx_append, renameCtx_concatCtx, renameCtx_shiftCtx,
      Term.rename_mkLetPair, rename_update] using h1
  | comm_pair_pair_l c x y hxy hs ht hu hxΘ hyΘ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_pair_l c (σ x) (σ y) (hne hxy) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ) (hu.rename σ) (hcv hxΘ) (hcv hyΘ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_pair_r c x y hxy hs ht hu hxΔ hyΔ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_pair_r c (σ x) (σ y) (hne hxy) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΔ) (hcv hyΔ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_letPair_l c d x y z w hxy hzw hs ht hu hxΘ hyΘ hxz hxw hyz hyw hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_letPair_l c d (σ x) (σ y) (σ z) (σ w) (hne hxy) (hne hzw) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΘ) (hcv hyΘ)
        (hne hxz) (hne hxw) (hne hyz) (hne hyw)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_letPair_r c d x y z w hxy hzw hs ht hu hxΔ hyΔ hzΓ hwΓ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_letPair_r c d (σ x) (σ y) (σ z) (σ w) (hne hxy) (hne hzw) (hs.rename σ)
        (ht.rename σ) (by simpa only [renameCtx_cons] using hu.rename σ)
        (hcv hxΔ) (hcv hyΔ) (hcv hzΓ) (hcv hwΓ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_box c d x y hxy hs ht hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair] using
      DefEq.comm_pair_box c d (σ x) (σ y) (hne hxy) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_letBox_l c d e x y z hxy hs ht hu hxΘ hyΘ hxz hyz hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair,
      Term.rename_mkLetBox] using
      DefEq.comm_pair_letBox_l c d e (σ x) (σ y) (σ z) (hne hxy) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΘ) (hcv hyΘ) (hne hxz) (hne hyz)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_pair_letBox_r c d e x y z hxy hs ht hu hxΔ hyΔ hzΓ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetPair,
      Term.rename_mkLetBox] using
      DefEq.comm_pair_letBox_r c d e (σ x) (σ y) (σ z) (hne hxy) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hxΔ) (hcv hyΔ) (hcv hzΓ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_letUnit_l d c f z hs ht hu hzΘ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_letUnit_l d c f (σ z) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ) (hu.rename σ) (hcv hzΘ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_letUnit_r d c f z hs ht hu hzΔ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_letUnit_r d c f (σ z) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hzΔ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_gate g i₀ Γ Δs s ts d c z hs hti₀ hts hdisj hv =>
    have h1 := DefEq.comm_box_gate g i₀ (renameCtx σ Γ) (fun i ↦ renameCtx σ (Δs i))
      (Term.rename σ s) (fun i ↦ Term.rename σ (ts i)) d c (σ z) (hs.rename σ)
      (by simpa only [renameCtx_cons] using hti₀.rename σ)
      (fun i hi ↦ (hts i hi).rename σ) (fun i hi ↦ hcv (hdisj i hi))
      (by simpa only [renameCtx_append, renameCtx_concatCtx, renameCtx_shiftCtx] using hv_ren hv)
    simpa [renameCtx_append, renameCtx_concatCtx, renameCtx_shiftCtx,
      Term.rename_mkLetBox, rename_update] using h1
  | comm_box_pair_l d c z hs ht hu hzΘ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_pair_l d c (σ z) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ) (hu.rename σ) (hcv hzΘ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_pair_r d c z hs ht hu hzΔ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_pair_r d c (σ z) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hzΔ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_letPair_l d c f z x y hxy hs ht hu hzΘ hzx hzy hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox,
      Term.rename_mkLetPair] using
      DefEq.comm_box_letPair_l d c f (σ z) (σ x) (σ y) (hne hxy) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hzΘ) (hne hzx) (hne hzy)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_letPair_r d c f z x y hxy hs ht hu hzΔ hxΓ hyΓ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox,
      Term.rename_mkLetPair] using
      DefEq.comm_box_letPair_r d c f (σ z) (σ x) (σ y) (hne hxy) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hzΔ) (hcv hxΓ) (hcv hyΓ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_box d e c z hs ht hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_box d e c (σ z) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_letBox_l d e c f z x hs ht hu hzΘ hzx hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_letBox_l d e c f (σ z) (σ x) (hs.rename σ)
        (by simpa only [renameCtx_cons] using ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hzΘ) (hne hzx)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)
  | comm_box_letBox_r d e c f z x hs ht hu hzΔ hxΓ hv =>
    simpa [renameCtx_append, renameCtx_shiftCtx, Term.rename_mkLetBox] using
      DefEq.comm_box_letBox_r d e c f (σ z) (σ x) (hs.rename σ) (ht.rename σ)
        (by simpa only [renameCtx_cons] using hu.rename σ) (hcv hzΔ) (hcv hxΓ)
        (by simpa only [renameCtx_append, renameCtx_shiftCtx] using hv_ren hv)

/-! ### Proposition 4: Functionality (`main.tex:282-289`) -/

private lemma functionality_mid_aux :
    ∀ (n : ℕ) {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s₁ s₂ t : Term chip},
      DefEq chip Γ s₁ s₂ A →
      ∀ (Dt : Deriv chip (Δ₁ ++ (x, d, A) :: Δ₂) t B),
      Dt.size ≤ n →
      CtxValid (Δ₁ ++ shiftCtx d Γ ++ Δ₂) →
      DefEq chip (Δ₁ ++ shiftCtx d Γ ++ Δ₂) (Term.subst t x s₁) (Term.subst t x s₂) B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ₁ Δ₂ x d A B s₁ s₂ t hs Dt hsz hv
    have hs₁ : HasType chip Γ s₁ A := hs.hasType_left
    have hs₂ : HasType chip Γ s₂ A := hs.hasType_right
    generalize hctx : Δ₁ ++ (x, d, A) :: Δ₂ = Θ at Dt
    cases Dt with
    | @exchange Γ₁ Γ₂ y z dy dz Ay Az _ _ D' =>
      have hsz' : D'.size < n := by simp at hsz; omega
      have hperm_Θ : (Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₂).Perm
          (Δ₁ ++ (x, d, A) :: Δ₂) := by
        rw [hctx]
        exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      have hmem : (x, d, A) ∈ Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₂ :=
        hperm_Θ.symm.mem_iff.mp (by simp)
      rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
      have hperm_rest : (L₁ ++ L₂).Perm (Δ₁ ++ Δ₂) := by
        have h1 : ((x, d, A) :: (L₁ ++ L₂)).Perm ((x, d, A) :: (Δ₁ ++ Δ₂)) := by
          have ha : (L₁ ++ (x, d, A) :: L₂).Perm ((x, d, A) :: (L₁ ++ L₂)) := List.perm_middle
          have hb : (Δ₁ ++ (x, d, A) :: Δ₂).Perm ((x, d, A) :: (Δ₁ ++ Δ₂)) := List.perm_middle
          exact ha.symm.trans (hL ▸ hperm_Θ.trans hb)
        exact h1.cons_inv
      have hperm_sub : (L₁ ++ shiftCtx d Γ ++ L₂).Perm (Δ₁ ++ shiftCtx d Γ ++ Δ₂) := by
        have ha : (L₁ ++ shiftCtx d Γ ++ L₂).Perm (shiftCtx d Γ ++ (L₁ ++ L₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := L₁) (l₂ := shiftCtx d Γ)).append_right L₂
        have hb : (Δ₁ ++ shiftCtx d Γ ++ Δ₂).Perm (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := Δ₁) (l₂ := shiftCtx d Γ)).append_right Δ₂
        exact ha.trans ((hperm_rest.append_left _).trans hb.symm)
      have hv' : CtxValid (L₁ ++ shiftCtx d Γ ++ L₂) := ctxValid_of_perm hperm_sub.symm hv
      let D'' := D'.castCtx hL
      have hsz'' : D''.size < n := by simpa only [D'', Deriv.size_castCtx] using hsz'
      exact (ih D''.size hsz'' hs D'' le_rfl hv').perm hperm_sub
    | var y A' =>
      cases Δ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hctx
        rcases hctx with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        rw [List.nil_append, List.append_nil, shiftCtx_zero]
        simp only [Term.subst_fvar, ↓reduceIte]
        exact hs
      | cons a l =>
        simp only [List.cons_append, List.cons.injEq] at hctx
        have hlen := congrArg List.length hctx.2
        simp at hlen
    | unit =>
      cases Δ₁ <;> simp at hctx
    | @letUnit Γs Δt s' t' _ d' Ds' Dt' hv_let =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Δ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hx_not_t : x ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_let).2.2 x (by simp [hΓs])
        have hv_sub : CtxValid (L₁ ++ shiftCtx (d - d') Γ ++ L₂) := by
          have hv1 : CtxValid (shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂) :=
            ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
          have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
              shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
            simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
          exact (ctxValid_shiftCtx_iff d' _).mp (hshift ▸ hv1)
        have ih_s := ih Ds'.size hsz_s hs Ds' le_rfl hv_sub
        have hshift_eq : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) ++ Δt =
            shiftCtx d' L₁ ++ shiftCtx d Γ ++ (shiftCtx d' L₂ ++ Δt) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]; congr 2; congr 1; omega
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hx_not_t,
          Term.subst_eq_of_notMem hx_not_t]
        rw [← hshift_eq] at hv ⊢
        exact DefEq.letUnit_cong d' ih_s (DefEq.refl ⟨Dt'⟩) hv
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_let).2.2 x (by simpa using hx) (by simp [hΔt])
        have hv_t : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
          have := ctxValid_append_right (Γ := shiftCtx d' Γs)
            (by simpa [List.append_assoc] using hv)
          simpa [List.append_assoc] using this
        let Dt'' := Dt'.castCtx hΔt
        have hsz_t' : Dt''.size < n := by simpa [Dt''] using hsz_t
        have ih_t := ih Dt''.size hsz_t' hs Dt'' le_rfl hv_t
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hx_not_s,
          Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using
          DefEq.letUnit_cong d' (DefEq.refl ⟨Ds'⟩) ih_t (by simpa [List.append_assoc] using hv)
    | @gate g Γs ts Ds' hv_gate =>
      rcases split_concatCtx hctx.symm with ⟨i₀, L₁, L₂, hi₀, hupd⟩
      rcases split_shiftCtx hi₀ with ⟨M₁, M₂, hΓi₀, hM₁, hM₂⟩
      have hsz_i₀ : (Ds' i₀).size < n := by
        simp at hsz
        have hle : (Ds' i₀).size ≤ ∑ i, (Ds' i).size :=
          Finset.single_le_sum (f := fun i ↦ (Ds' i).size) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₀)
        omega
      let dg : ℤ := -(chip.duration g : ℤ)
      let Γs' : Fin (chip.arity g) → Ctx chip :=
        Function.update Γs i₀ (M₁ ++ shiftCtx (d - dg) Γ ++ M₂)
      have hconcat_eq : (concatCtx fun i ↦ shiftCtx dg (Γs' i)) = Δ₁ ++ shiftCtx d Γ ++ Δ₂ := by
        have hfun : (fun i ↦ shiftCtx dg (Γs' i)) =
            Function.update (fun i ↦ shiftCtx dg (Γs i)) i₀ (L₁ ++ shiftCtx d Γ ++ L₂) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Γs', Function.update_self, shiftCtx_append, shiftCtx_add]
            rw [hM₁, hM₂]; congr 2; congr 1; omega
          · simp [Γs', Function.update_of_ne hi]
        rw [hfun]; exact hupd (shiftCtx d Γ)
      have hv_i₀ : CtxValid (M₁ ++ shiftCtx (d - dg) Γ ++ M₂) := by
        have hv_all : CtxValid (concatCtx fun i ↦ shiftCtx dg (Γs' i)) := hconcat_eq ▸ hv
        have hsub : CtxValid (shiftCtx dg (Γs' i₀)) := by
          have hnodup : (ctxVars (concatCtx fun i ↦ shiftCtx dg (Γs' i))).Nodup := hv_all
          rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
          exact hnodup.1 (ctxVars (shiftCtx dg (Γs' i₀))) (List.mem_ofFn.mpr ⟨i₀, rfl⟩)
        rw [ctxValid_shiftCtx_iff] at hsub
        simpa [Γs'] using hsub
      let Ds_i₀ : Deriv chip (M₁ ++ (x, d - dg, A) :: M₂) (ts i₀) (.qubit (chip.qubits g i₀)) :=
        (Ds' i₀).castCtx hΓi₀
      have hsz_i₀' : Ds_i₀.size < n := by simpa only [Ds_i₀, Deriv.size_castCtx] using hsz_i₀
      have ih_i₀ := ih Ds_i₀.size hsz_i₀' hs Ds_i₀ le_rfl hv_i₀
      have hx_not_other : ∀ i, i ≠ i₀ → x ∉ Term.fvSet (ts i) := by
        intro i hi
        rw [(Ds' i).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
        intro hxi
        have hnodup : (ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j))).Nodup := hv_gate
        rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
        have hpw := hnodup.2
        have hdisj : List.Disjoint (ctxVars (shiftCtx dg (Γs i)))
            (ctxVars (shiftCtx dg (Γs i₀))) := by
          rw [List.pairwise_iff_get] at hpw
          by_cases hlt : i.val < i₀.val
          · have hget := hpw ⟨i.val, by simp⟩ ⟨i₀.val, by simp⟩ (by simpa using hlt)
            simpa [List.get_ofFn] using hget
          · have hgt : i₀.val < i.val := by omega
            have hget := hpw ⟨i₀.val, by simp⟩ ⟨i.val, by simp⟩ (by simpa using hgt)
            exact (by simpa [List.get_ofFn] using hget : List.Disjoint _ _).symm
        exact hdisj (by simpa using hxi) (by rw [hi₀]; simp)
      have hts_eq : ∀ s, (fun i ↦ Term.subst (ts i) x s) =
          Function.update ts i₀ (Term.subst (ts i₀) x s) := by
        intro s; funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi, Term.subst_eq_of_notMem (hx_not_other i hi)]
      rw [Term.subst_gate, Term.subst_gate, hts_eq s₁, hts_eq s₂, ← hconcat_eq]
      apply DefEq.gate_cong g Γs'
        (Function.update ts i₀ (Term.subst (ts i₀) x s₁))
        (Function.update ts i₀ (Term.subst (ts i₀) x s₂))
      · intro i
        by_cases hi : i = i₀
        · subst hi; simpa [Γs'] using ih_i₀
        · simp only [Γs', Function.update_of_ne hi]; exact DefEq.refl ⟨Ds' i⟩
      · exact hconcat_eq ▸ hv
    | @pair Γs Δt s' t' As Bt Ds' Dt' hv_pair =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, rfl, rfl⟩ | ⟨Δ₁', rfl, rfl⟩
      · have hx_not_t : x ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_pair).2.2 x (by simp)
        have hv_s : CtxValid (Δ₁ ++ shiftCtx d Γ ++ Γ₂) :=
          ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
        have ih_s := ih Ds'.size hsz_s hs Ds' le_rfl hv_s
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hx_not_t,
          Term.subst_eq_of_notMem hx_not_t]
        simpa [List.append_assoc] using
          DefEq.pair_cong ih_s (DefEq.refl ⟨Dt'⟩) (by simpa [List.append_assoc] using hv)
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_pair).2.2 x hx (by simp)
        have hv_t : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
          have := ctxValid_append_right (Γ := Γs) (by simpa [List.append_assoc] using hv)
          simpa [List.append_assoc] using this
        have ih_t := ih Dt'.size hsz_t hs Dt' le_rfl hv_t
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hx_not_s,
          Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using
          DefEq.pair_cong (DefEq.refl ⟨Ds'⟩) ih_t (by simpa [List.append_assoc] using hv)
    | @letPair Γs Δt s' t' A' B' C' d' y z hyz hy hz hyΔ hzΔ Ds' Dt' hv_lp =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Δ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hx_not_t : x ∉ Term.fvSet t' := by
          intro hxt
          have hmem : x ∈ Term.fvSet (Term.open2 t' (.fvar y) (.fvar z)) := by
            rw [← Term.mem_fvMultiset_iff] at hxt ⊢
            rw [Term.open2_eq]
            rw [Term.fvMultiset_openRec_fvar, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hxt)))
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          simp only [ctxVars_cons, List.mem_cons] at hmem
          have hx_in_Γs : x ∈ ctxVars (shiftCtx d' (L₁ ++ (x, d - d', A) :: L₂)) := by
            rw [hΓs]; simp
          have hx_not_Δt : x ∉ ctxVars Δt := (ctxValid_append_iff.mp hv_lp).2.2 x hx_in_Γs
          rcases hmem with rfl | rfl | hxΔt
          · exact hy hxt
          · exact hz hxt
          · exact hx_not_Δt hxΔt
        have hv_sub : CtxValid (L₁ ++ shiftCtx (d - d') Γ ++ L₂) := by
          have hv1 : CtxValid (shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂) :=
            ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
          have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
              shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
            simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
          exact (ctxValid_shiftCtx_iff d' _).mp (hshift ▸ hv1)
        have ih_s := ih Ds'.size hsz_s hs Ds' le_rfl hv_sub
        have hshift_eq : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) ++ Δt =
            shiftCtx d' L₁ ++ shiftCtx d Γ ++ (shiftCtx d' L₂ ++ Δt) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]; congr 2; congr 1; omega
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hx_not_t,
          Term.subst_eq_of_notMem hx_not_t]
        rw [← hshift_eq] at hv ⊢
        exact DefEq.letPair_cong d' y z hyz hy hz hy hz hyΔ hzΔ ih_s (DefEq.refl ⟨Dt'⟩) hv
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_lp).2.2 x (by simpa using hx) (by simp [hΔt])
        let avoid : Finset Var :=
          Term.fvSet t' ∪ ctxVarSet Δt ∪ ctxVarSet Γ ∪ {x, y, z} ∪
            ctxVarSet (Δ₁' ++ shiftCtx d Γ ++ Δ₂)
        let y' : Var := freshVar avoid
        have hy'_not : y' ∉ avoid := freshVar_notMem avoid
        let z' : Var := freshVar (insert y' avoid)
        have hz'_not : z' ∉ insert y' avoid := freshVar_notMem (insert y' avoid)
        have hy'z' : y' ≠ z' := fun heq ↦ hz'_not (by simp [heq])
        have hy'_ne_z : y' ≠ z := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hy'_ne_x : y' ≠ x := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hz'_ne_x : z' ≠ x := fun heq ↦ hz'_not (by simp [avoid, heq])
        let σ : Equiv.Perm Var := (Equiv.swap y y').trans (Equiv.swap z z')
        have hσ_y : σ y = y' := by
          simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy'_ne_z hy'z']
        have hσ_z : σ z = z' := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne hyz.symm hy'_ne_z.symm, Equiv.swap_apply_left]
        have hσ_fix : ∀ w, w ≠ y → w ≠ z → w ≠ y' → w ≠ z' → σ w = w := by
          intro w hwy hwz hwy' hwz'
          simp [σ, Equiv.swap_apply_of_ne_of_ne hwy hwy', Equiv.swap_apply_of_ne_of_ne hwz hwz']
        have hσ_t' : Term.rename σ t' = t' := by
          apply Term.rename_eq_self
          intro w hw
          exact hσ_fix w (fun h ↦ hy (h ▸ hw)) (fun h ↦ hz (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
            (fun h ↦ hz'_not (by simp [avoid, h ▸ hw]))
        have hσ_Δt : renameCtx σ Δt = Δt := by
          apply renameCtx_eq_self
          intro w hw
          exact hσ_fix w (fun h ↦ hyΔ (h ▸ hw)) (fun h ↦ hzΔ (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
            (fun h ↦ hz'_not (by simp [avoid, h ▸ hw]))
        let Dt_ren : Deriv chip (((y', d', A') :: (z', d', B') :: Δ₁') ++ (x, d, A) :: Δ₂)
            (Term.open2 t' (.fvar y') (.fvar z')) B :=
          ((Dt'.rename σ).castCtx (by
            rw [renameCtx_cons, renameCtx_cons, hσ_y, hσ_z, hσ_Δt, hΔt]; rfl)).castTerm
            (by rw [Term.rename_open2, Term.rename_fvar, Term.rename_fvar, hσ_y, hσ_z, hσ_t'])
        have hsz_ren : Dt_ren.size < n := by
          simpa only [Dt_ren, Deriv.size_castTerm, Deriv.size_castCtx,
            Deriv.size_rename] using hsz_t
        have hy'_not_sub : y' ∉ ctxVars (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := fun h ↦
          hy'_not (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))
        have hz'_not_sub : z' ∉ ctxVars (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := fun h ↦
          hz'_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h)))
        have hv_t_new : CtxValid (((y', d', A') :: (z', d', B') :: Δ₁') ++ shiftCtx d Γ ++ Δ₂) := by
          have hv_sub : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
            have := ctxValid_append_right (Γ := shiftCtx d' Γs)
              (by simpa [List.append_assoc] using hv)
            simpa [List.append_assoc] using this
          simp only [List.cons_append]
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hy'z'] using hy'_not_sub, hz'_not_sub, hv_sub⟩
        have ih_t := ih Dt_ren.size hsz_ren hs Dt_ren le_rfl hv_t_new
        rw [Term.subst_open2_var hy'_ne_x.symm hz'_ne_x.symm hs₁.lc,
          Term.subst_open2_var hy'_ne_x.symm hz'_ne_x.symm hs₂.lc] at ih_t
        have hy'_not_sub1 : y' ∉ Term.fvSet (Term.subst t' x s₁) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [hs₁.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        have hz'_not_sub1 : z' ∉ Term.fvSet (Term.subst t' x s₁) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hz'_not (by simp [avoid, h]))
            (by rw [hs₁.fvSet_eq_ctxVarSet]; exact fun h ↦ hz'_not (by simp [avoid, h]))
        have hy'_not_sub2 : y' ∉ Term.fvSet (Term.subst t' x s₂) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [hs₂.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        have hz'_not_sub2 : z' ∉ Term.fvSet (Term.subst t' x s₂) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hz'_not (by simp [avoid, h]))
            (by rw [hs₂.fvSet_eq_ctxVarSet]; exact fun h ↦ hz'_not (by simp [avoid, h]))
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hx_not_s,
          Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using
          DefEq.letPair_cong d' y' z' hy'z' hy'_not_sub1 hz'_not_sub1 hy'_not_sub2 hz'_not_sub2
            hy'_not_sub hz'_not_sub (DefEq.refl ⟨Ds'⟩) (by simpa [List.append_assoc] using ih_t)
            (by simpa [List.append_assoc] using hv)
    | @box Γ' t' A' d' Dt' =>
      have hsz' : Dt'.size < n := by simp at hsz; omega
      rcases split_shiftCtx hctx.symm with ⟨L₁, L₂, rfl, rfl, rfl⟩
      have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
          shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
      have hv' : CtxValid (L₁ ++ shiftCtx (d - d') Γ ++ L₂) :=
        (ctxValid_shiftCtx_iff d' _).mp (hshift ▸ hv)
      have ih_t := ih Dt'.size hsz' hs Dt' le_rfl hv'
      exact hshift ▸ DefEq.box_cong d' ih_t
    | @letBox Γs Δt s' t' A' B' d' e' y hy hyΔ Ds' Dt' hv_lb =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Δ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hx_not_t : x ∉ Term.fvSet t' := by
          intro hxt
          have hmem : x ∈ Term.fvSet (Term.open1 t' (.fvar y)) := by
            rw [← Term.mem_fvMultiset_iff] at hxt ⊢
            rw [Term.open1_eq, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl hxt)
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          simp only [ctxVars_cons, List.mem_cons] at hmem
          have hx_in_Γs : x ∈ ctxVars (shiftCtx (e' - d') (L₁ ++ (x, d - (e' - d'), A) :: L₂)) := by
            rw [hΓs]; simp
          have hx_not_Δt : x ∉ ctxVars Δt := (ctxValid_append_iff.mp hv_lb).2.2 x hx_in_Γs
          rcases hmem with rfl | hxΔt
          · exact hy hxt
          · exact hx_not_Δt hxΔt
        have hv_sub : CtxValid (L₁ ++ shiftCtx (d - (e' - d')) Γ ++ L₂) := by
          have hv1 : CtxValid (shiftCtx (e' - d') L₁ ++ shiftCtx d Γ ++ shiftCtx (e' - d') L₂) :=
            ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
          have hshift : shiftCtx (e' - d') (L₁ ++ shiftCtx (d - (e' - d')) Γ ++ L₂) =
              shiftCtx (e' - d') L₁ ++ shiftCtx d Γ ++ shiftCtx (e' - d') L₂ := by
            simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
          exact (ctxValid_shiftCtx_iff (e' - d') _).mp (hshift ▸ hv1)
        have ih_s := ih Ds'.size hsz_s hs Ds' le_rfl hv_sub
        have hshift_eq : shiftCtx (e' - d') (L₁ ++ shiftCtx (d - (e' - d')) Γ ++ L₂) ++ Δt =
            shiftCtx (e' - d') L₁ ++ shiftCtx d Γ ++ (shiftCtx (e' - d') L₂ ++ Δt) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]; congr 2; congr 1; omega
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hx_not_t,
          Term.subst_eq_of_notMem hx_not_t]
        rw [← hshift_eq] at hv ⊢
        exact DefEq.letBox_cong d' e' y hy hy hyΔ ih_s (DefEq.refl ⟨Dt'⟩) hv
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_lb).2.2 x (by simpa using hx) (by simp [hΔt])
        let avoid : Finset Var :=
          Term.fvSet t' ∪ ctxVarSet Δt ∪ ctxVarSet Γ ∪ {x, y} ∪
            ctxVarSet (Δ₁' ++ shiftCtx d Γ ++ Δ₂)
        let y' : Var := freshVar avoid
        have hy'_not : y' ∉ avoid := freshVar_notMem avoid
        have hy'_ne_x : y' ≠ x := fun heq ↦ hy'_not (by simp [avoid, heq])
        let σ : Equiv.Perm Var := Equiv.swap y y'
        have hσ_y : σ y = y' := Equiv.swap_apply_left y y'
        have hσ_t' : Term.rename σ t' = t' := by
          apply Term.rename_eq_self
          intro w hw
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
        have hσ_Δt : renameCtx σ Δt = Δt := by
          apply renameCtx_eq_self
          intro w hw
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hyΔ (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
        let Dt_ren : Deriv chip (((y', e', A') :: Δ₁') ++ (x, d, A) :: Δ₂)
            (Term.open1 t' (.fvar y')) B :=
          ((Dt'.rename σ).castCtx (by
            rw [renameCtx_cons, hσ_y, hσ_Δt, hΔt]; rfl)).castTerm
            (by rw [Term.rename_open1, Term.rename_fvar, hσ_y, hσ_t'])
        have hsz_ren : Dt_ren.size < n := by
          simpa only [Dt_ren, Deriv.size_castTerm, Deriv.size_castCtx,
            Deriv.size_rename] using hsz_t
        have hy'_not_sub : y' ∉ ctxVars (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := fun h ↦
          hy'_not (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))
        have hv_t_new : CtxValid (((y', e', A') :: Δ₁') ++ shiftCtx d Γ ++ Δ₂) := by
          have hv_sub : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
            have := ctxValid_append_right (Γ := shiftCtx (e' - d') Γs)
              (by simpa [List.append_assoc] using hv)
            simpa [List.append_assoc] using this
          simp only [List.cons_append]
          exact ctxValid_cons_iff.mpr ⟨hy'_not_sub, hv_sub⟩
        have ih_t := ih Dt_ren.size hsz_ren hs Dt_ren le_rfl hv_t_new
        rw [Term.subst_open1_var hy'_ne_x.symm hs₁.lc,
          Term.subst_open1_var hy'_ne_x.symm hs₂.lc] at ih_t
        have hy'_not_sub1 : y' ∉ Term.fvSet (Term.subst t' x s₁) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [hs₁.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        have hy'_not_sub2 : y' ∉ Term.fvSet (Term.subst t' x s₂) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [hs₂.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hx_not_s,
          Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using
          DefEq.letBox_cong d' e' y' hy'_not_sub1 hy'_not_sub2 hy'_not_sub
            (DefEq.refl ⟨Ds'⟩) (by simpa [List.append_assoc] using ih_t)
            (by simpa [List.append_assoc] using hv)

/-- Generalized Functionality (Proposition 4, middle-context form): if `Γ ⊢ s₁ = s₂ : A` and
`Δ₁, x :^d A, Δ₂ ⊢ t : B`, then `Δ₁, d + Γ, Δ₂ ⊢ t[x := s₁] = t[x := s₂] : B`. -/
theorem functionality_mid {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip}
    {s₁ s₂ t : Term chip}
    (hs : DefEq chip Γ s₁ s₂ A) (ht : HasType chip (Δ₁ ++ (x, d, A) :: Δ₂) t B)
    (hv : CtxValid (Δ₁ ++ shiftCtx d Γ ++ Δ₂)) :
    DefEq chip (Δ₁ ++ shiftCtx d Γ ++ Δ₂) (Term.subst t x s₁) (Term.subst t x s₂) B :=
  ht.elim fun Dt ↦ functionality_mid_aux Dt.size hs Dt le_rfl hv

/-- Proposition 4 (Functionality, `main.tex:282-289`): if `Γ ⊢ s₁ = s₂ : A` and
`x :^d A, Δ ⊢ t : B`, then `d + Γ, Δ ⊢ t[x := s₁] = t[x := s₂] : B`. -/
theorem functionality {Γ Δ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip}
    {s₁ s₂ t : Term chip}
    (hs : DefEq chip Γ s₁ s₂ A) (ht : HasType chip ((x, d, A) :: Δ) t B)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ) (Term.subst t x s₁) (Term.subst t x s₂) B :=
  functionality_mid (Δ₁ := []) hs ht hv

end DefEq

/-! ### Compiling witnesses for source typos at `main.tex:304` and `main.tex:516` -/

/-- Compiling witness for the source typo at `main.tex:304` (Proposition 5, first rule):
under the literal second premise `x :^0 1 ⊢ x : 1` (with `s = *`, `u = y`, `Γ = Δ = Θ = []`,
`d = e = 0`), the conclusion `[] ⊢ let * = * in x : 1` is not derivable because `x` remains
free in `let * = * in x`. -/
theorem not_hasType_literal_prop5_letUnit (x : Var) :
    ¬ HasType chip [] (.letUnit .unit (.fvar x)) .unit := by
  intro h
  have hfv := h.fvSet_eq_ctxVarSet
  have hx : x ∈ Term.fvSet (.letUnit .unit (.fvar x) : Term chip) := by simp
  rw [hfv] at hx
  simp at hx

/-- Compiling witness for the source typo at `main.tex:516` (Syntactic Model `I → d ⊙ I`):
the literal term `x :^0 1 ⊢ box d x : ⊞ d 1` is not derivable whenever `d ≠ 0`. -/
theorem not_hasType_box_var_zero {d : ℤ} (hd : d ≠ 0) (x : Var) :
    ¬ HasType chip [(x, 0, .unit)] (.box d (.fvar x)) (.box d .unit) := by
  rintro ⟨D⟩
  have hinv : ∀ {Γ : Ctx chip}, Deriv chip Γ (.box d (.fvar x)) (.box d .unit) →
      ∃ Γ', Γ.Perm (shiftCtx d Γ') ∧ HasType chip Γ' (.fvar x) .unit := by
    intro Γ D₀
    generalize hu : Term.box d (.fvar x) = u at D₀
    generalize hT : Ty.box d .unit = T at D₀
    induction D₀ with
    | exchange _ ih =>
      rcases ih hu hT with ⟨Γ', hp, hx⟩
      exact ⟨Γ', (List.Perm.append_left _ (List.Perm.swap _ _ _)).symm.trans hp, hx⟩
    | box d' Dt =>
      injection hu with hd' hx; subst hd'; subst hx
      injection hT with _ hA; subst hA
      exact ⟨_, List.Perm.refl _, ⟨Dt⟩⟩
    | _ => cases hu
  rcases hinv D with ⟨Γ', hp, ⟨Dx⟩⟩
  have hvar : ∀ {Γ : Ctx chip}, Deriv chip Γ (.fvar x) .unit → Γ = [(x, 0, .unit)] := by
    intro Γ D₁
    generalize hu : Term.fvar x = u at D₁
    generalize hT : (Ty.unit : Ty chip) = T at D₁
    induction D₁ with
    | exchange _ ih =>
      have heq := ih hu hT
      have hlen := congrArg List.length heq
      simp at hlen
      omega
    | var y _ =>
      injection hu with hxy; subst hxy; subst hT; rfl
    | _ => cases hu
  rw [hvar Dx] at hp
  have heq : ([(x, 0, .unit)] : Ctx chip) = [(x, d + 0, .unit)] :=
    List.Perm.singleton_eq hp
  simp only [List.cons.injEq, Prod.mk.injEq, add_zero, true_and, and_true] at heq
  exact hd heq.symm

/-- Sharp repair for `main.tex:516`: the well-typed syntactic morphism `I → d ⊙ I` is
`x :^0 1 ⊢ let * = x in box d * : ⊞ d 1`. -/
theorem hasType_unit_to_box_unit (d : ℤ) (x : Var) :
    HasType chip [(x, 0, .unit)] (.letUnit (.fvar x) (.box d .unit)) (.box d .unit) := by
  have hv : CtxValid (shiftCtx 0 [(x, 0, .unit)] ++ ([] : Ctx chip)) := by simp [ctxValid_cons_iff]
  simpa using HasType.letUnit 0 (HasType.var x .unit) (HasType.box d HasType.unit) hv

end Papers.arxiv_2510_03130
