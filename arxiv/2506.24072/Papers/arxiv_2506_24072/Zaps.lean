module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.Protocols

/-!
# Typed Terms, Zappable Terms, and the Zap Operation

This module formalizes Section 3.1 (`main.tex:516–568`) of R Ramanujam, Vaishnavi Sundararajan,
and S P Suresh, *Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.typedSet`, `IsTyped`: typed terms (`def:zappable`, `main.tex:518`).
* `Papers.arxiv_2506_24072.IsZappableLiteral`, `IsZappable`: literal non-atomic zappability
  (`def:zappable`) and its sharp repair also zapping untyped atomic names.
* `Papers.arxiv_2506_24072.zapLiteral`, `zap`: literal and repaired zap operations
  (`def:zap`, `main.tex:521–529`).

## Main results

* `Papers.arxiv_2506_24072.zap_nf_xor`, `zapLiteral_nf_xor`: Corollary `cor:normintsub` (2)
  (`main.tex:555–556`).
* `Papers.arxiv_2506_24072.zap_nf_xor_of_normalized`, `zapLiteral_nf_xor_of_normalized`:
  extension of `zap`/`zapLiteral` XOR-homomorphism to arbitrary lists of normalized terms.
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

section Zaps
variable {V : Type u} {N : Type v} {K : Type w}
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

/-! ### Typed and zappable terms (`def:zappable`, `main.tex:517–519`) -/

/-- The finite set of typed terms `nf(Dσ)` for a run (`main.tex:518`). -/
def typedSet {k : ℕ} (zero : N) (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) (σ : Subst V N K) : Finset (Term V N K) :=
  σ.nfApplySet zero (stdNonVarSet keyToName secret prot sessions ξ)

theorem mem_typedSet {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K} {t : Term V N K} :
    t ∈ typedSet zero keyToName secret prot sessions ξ σ ↔
      ∃ u ∈ stdNonVarSet keyToName secret prot sessions ξ, Term.nf zero (σ.apply u) = t :=
  Subst.mem_nfApplySet

/-- A term `t` is *typed* with respect to `Tset` (`def:zappable`, `main.tex:518`) if `t` is
standard, normalized, and belongs to `Tset`. -/
@[expose] def IsTyped (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) : Prop :=
  t.IsStandard ∧ Term.IsNormalized zero t ∧ t ∈ Tset

/-- Literal Definition `def:zappable` (`main.tex:518`): a non-atomic standard term `t` is literally
zappable if `nf(t) ∉ Tset`. -/
@[expose] def IsZappableLiteral (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) : Prop :=
  ¬ t.IsAtomic ∧ t.IsStandard ∧ Term.nf zero t ∉ Tset

/-- Sharp repaired Definition `def:zappable`: any standard term `t` (including atomic names) is
zappable if `nf(t) ∉ Tset`. -/
@[expose] def IsZappable (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) : Prop :=
  t.IsStandard ∧ Term.nf zero t ∉ Tset

/-! ### Literal and repaired `zap` (`def:zap`, `main.tex:521–529`) -/

mutual
  /-- Literal Definition `def:zap` (`main.tex:521–529`): leaves all atomic names unchanged and
  replaces zappable compound standard terms by `0`. -/
  def zapLiteral (zero : N) (Tset : Finset (Term V N K)) : Term V N K → Term V N K
    | .var x => .var x
    | .name a => .name a
    | .pk k => if Term.pk k ∈ Tset then .pk k else .name zero
    | .pair u v =>
        if Term.nf zero (.pair u v) ∈ Tset then
          .pair (zapLiteral zero Tset u) (zapLiteral zero Tset v)
        else .name zero
    | .senc u v =>
        if Term.nf zero (.senc u v) ∈ Tset then
          .senc (zapLiteral zero Tset u) (zapLiteral zero Tset v)
        else .name zero
    | .aenc u k =>
        if Term.nf zero (.aenc u k) ∈ Tset then
          .aenc (zapLiteral zero Tset u) k
        else .name zero
    | .xor ts => Term.nf zero (.xor (zapLiteralList zero Tset ts))

  /-- Elementwise `zapLiteral` on a list of terms. -/
  def zapLiteralList (zero : N) (Tset : Finset (Term V N K)) :
      List (Term V N K) → List (Term V N K)
    | [] => []
    | t :: ts => zapLiteral zero Tset t :: zapLiteralList zero Tset ts
end

mutual
  /-- Repaired `zap` operation: zaps every standard term `t` with `nf(t) ∉ Tset` (including
  untyped atomic names `a ∉ Tset`) to `0`, and recurses structurally otherwise. -/
  def zap (zero : N) (Tset : Finset (Term V N K)) : Term V N K → Term V N K
    | .var x => .var x
    | .name a => if Term.name a ∈ Tset then .name a else .name zero
    | .pk k => if Term.pk k ∈ Tset then .pk k else .name zero
    | .pair u v =>
        if Term.nf zero (.pair u v) ∈ Tset then
          .pair (zap zero Tset u) (zap zero Tset v)
        else .name zero
    | .senc u v =>
        if Term.nf zero (.senc u v) ∈ Tset then
          .senc (zap zero Tset u) (zap zero Tset v)
        else .name zero
    | .aenc u k =>
        if Term.nf zero (.aenc u k) ∈ Tset then
          .aenc (zap zero Tset u) k
        else .name zero
    | .xor ts => Term.nf zero (.xor (zapList zero Tset ts))

  /-- Elementwise `zap` on a list of terms. -/
  def zapList (zero : N) (Tset : Finset (Term V N K)) : List (Term V N K) → List (Term V N K)
    | [] => []
    | t :: ts => zap zero Tset t :: zapList zero Tset ts
end

private theorem zapLiteralList_eq_map (zero : N) (Tset : Finset (Term V N K)) :
    ∀ ts : List (Term V N K), zapLiteralList zero Tset ts = ts.map (zapLiteral zero Tset)
  | [] => rfl
  | t :: ts => by simp [zapLiteralList, zapLiteralList_eq_map zero Tset ts]

private theorem zapList_eq_map (zero : N) (Tset : Finset (Term V N K)) :
    ∀ ts : List (Term V N K), zapList zero Tset ts = ts.map (zap zero Tset)
  | [] => rfl
  | t :: ts => by simp [zapList, zapList_eq_map zero Tset ts]

@[simp] theorem zapLiteral_var (zero : N) (Tset : Finset (Term V N K)) (x : V) :
    zapLiteral zero Tset (.var x) = .var x := by simp [zapLiteral]
@[simp] theorem zapLiteral_name (zero : N) (Tset : Finset (Term V N K)) (a : N) :
    zapLiteral zero Tset (.name a) = .name a := by simp [zapLiteral]
theorem zapLiteral_pk (zero : N) (Tset : Finset (Term V N K)) (k : K) :
    zapLiteral zero Tset (.pk k) = if Term.pk k ∈ Tset then .pk k else .name zero := by
  simp [zapLiteral]
theorem zapLiteral_pair (zero : N) (Tset : Finset (Term V N K)) (u v : Term V N K) :
    zapLiteral zero Tset (.pair u v) =
      if Term.nf zero (.pair u v) ∈ Tset then
        .pair (zapLiteral zero Tset u) (zapLiteral zero Tset v)
      else .name zero := by simp [zapLiteral]
theorem zapLiteral_senc (zero : N) (Tset : Finset (Term V N K)) (u v : Term V N K) :
    zapLiteral zero Tset (.senc u v) =
      if Term.nf zero (.senc u v) ∈ Tset then
        .senc (zapLiteral zero Tset u) (zapLiteral zero Tset v)
      else .name zero := by simp [zapLiteral]
theorem zapLiteral_aenc (zero : N) (Tset : Finset (Term V N K)) (u : Term V N K) (k : K) :
    zapLiteral zero Tset (.aenc u k) =
      if Term.nf zero (.aenc u k) ∈ Tset then .aenc (zapLiteral zero Tset u) k
      else .name zero := by simp [zapLiteral]
theorem zapLiteral_xor (zero : N) (Tset : Finset (Term V N K)) (ts : List (Term V N K)) :
    zapLiteral zero Tset (.xor ts) = Term.nf zero (.xor (ts.map (zapLiteral zero Tset))) := by
  simp [zapLiteral, zapLiteralList_eq_map]

@[simp] theorem zap_var (zero : N) (Tset : Finset (Term V N K)) (x : V) :
    zap zero Tset (.var x) = .var x := by simp [zap]
theorem zap_name (zero : N) (Tset : Finset (Term V N K)) (a : N) :
    zap zero Tset (.name a) = if Term.name a ∈ Tset then .name a else .name zero := by simp [zap]
@[simp] theorem zap_name_zero (zero : N) (Tset : Finset (Term V N K)) :
    zap zero Tset (.name zero) = .name zero := by
  rw [zap_name]; split_ifs <;> rfl
theorem zap_pk (zero : N) (Tset : Finset (Term V N K)) (k : K) :
    zap zero Tset (.pk k) = if Term.pk k ∈ Tset then .pk k else .name zero := by simp [zap]
theorem zap_pair (zero : N) (Tset : Finset (Term V N K)) (u v : Term V N K) :
    zap zero Tset (.pair u v) =
      if Term.nf zero (.pair u v) ∈ Tset then .pair (zap zero Tset u) (zap zero Tset v)
      else .name zero := by simp [zap]
theorem zap_senc (zero : N) (Tset : Finset (Term V N K)) (u v : Term V N K) :
    zap zero Tset (.senc u v) =
      if Term.nf zero (.senc u v) ∈ Tset then .senc (zap zero Tset u) (zap zero Tset v)
      else .name zero := by simp [zap]
theorem zap_aenc (zero : N) (Tset : Finset (Term V N K)) (u : Term V N K) (k : K) :
    zap zero Tset (.aenc u k) =
      if Term.nf zero (.aenc u k) ∈ Tset then .aenc (zap zero Tset u) k else .name zero := by
  simp [zap]
theorem zap_xor (zero : N) (Tset : Finset (Term V N K)) (ts : List (Term V N K)) :
    zap zero Tset (.xor ts) = Term.nf zero (.xor (ts.map (zap zero Tset))) := by
  simp [zap, zapList_eq_map]

/-- `zapLiteral zero Tset t` is always normalized (`main.tex:528`). -/
theorem isNormalized_zapLiteral (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) :
    Term.IsNormalized zero (zapLiteral zero Tset t) := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      Term.IsNormalized zero (zapLiteral zero Tset t) from h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var _ => simp [Term.isNormalized_var]
    | name _ => simp [Term.isNormalized_name]
    | pk k =>
      rw [zapLiteral_pk]; split_ifs
      · exact Term.isNormalized_pk zero k
      · exact Term.isNormalized_name zero zero
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      rw [zapLiteral_pair]; split_ifs
      · exact Term.isNormalized_pair_iff.mpr ⟨ih u (by omega), ih v (by omega)⟩
      · exact Term.isNormalized_name zero zero
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      rw [zapLiteral_senc]; split_ifs
      · exact Term.isNormalized_senc_iff.mpr ⟨ih u (by omega), ih v (by omega)⟩
      · exact Term.isNormalized_name zero zero
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      rw [zapLiteral_aenc]; split_ifs
      · exact Term.isNormalized_aenc_iff.mpr (ih u (by omega))
      · exact Term.isNormalized_name zero zero
    | xor ts =>
      rw [zapLiteral_xor]; exact Term.isNormalized_nf zero _

/-- `zap zero Tset t` is always normalized (`main.tex:528`). -/
theorem isNormalized_zap (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) :
    Term.IsNormalized zero (zap zero Tset t) := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      Term.IsNormalized zero (zap zero Tset t) from h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var _ => simp [Term.isNormalized_var]
    | name a =>
      rw [zap_name]; split_ifs
      · exact Term.isNormalized_name zero a
      · exact Term.isNormalized_name zero zero
    | pk k =>
      rw [zap_pk]; split_ifs
      · exact Term.isNormalized_pk zero k
      · exact Term.isNormalized_name zero zero
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      rw [zap_pair]; split_ifs
      · exact Term.isNormalized_pair_iff.mpr ⟨ih u (by omega), ih v (by omega)⟩
      · exact Term.isNormalized_name zero zero
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      rw [zap_senc]; split_ifs
      · exact Term.isNormalized_senc_iff.mpr ⟨ih u (by omega), ih v (by omega)⟩
      · exact Term.isNormalized_name zero zero
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      rw [zap_aenc]; split_ifs
      · exact Term.isNormalized_aenc_iff.mpr (ih u (by omega))
      · exact Term.isNormalized_name zero zero
    | xor ts =>
      rw [zap_xor]; exact Term.isNormalized_nf zero _

theorem vars_zap_subset (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) :
    (zap zero Tset t).vars ⊆ t.vars := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n → (zap zero Tset t).vars ⊆ t.vars from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var _ => simp
    | name _ => rw [zap_name]; split_ifs <;> simp
    | pk _ => rw [zap_pk]; split_ifs <;> simp
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      rw [zap_pair]; split_ifs
      · rw [Term.vars_pair, Term.vars_pair]
        exact Finset.union_subset_union (ih u (by omega)) (ih v (by omega))
      · simp
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      rw [zap_senc]; split_ifs
      · rw [Term.vars_senc, Term.vars_senc]
        exact Finset.union_subset_union (ih u (by omega)) (ih v (by omega))
      · simp
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      rw [zap_aenc]; split_ifs
      · rw [Term.vars_aenc, Term.vars_aenc]
        exact ih u (by omega)
      · simp
    | xor ts =>
      rw [zap_xor]
      refine (Term.vars_nf_subset zero _).trans ?_
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          (Term.xor (l.map (zap zero Tset))).vars ⊆ (Term.xor l).vars := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, Term.vars_xor_cons]
          exact Finset.union_subset_union (ih a (hl a List.mem_cons_self))
            (iha (fun w hw => hl w (List.mem_cons_of_mem a hw)))
      exact hlist ts (fun w hw => by have := Term.treeSize_lt_xor hw; omega)

theorem vars_zapLiteral_subset (zero : N) (Tset : Finset (Term V N K)) (t : Term V N K) :
    (zapLiteral zero Tset t).vars ⊆ t.vars := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      (zapLiteral zero Tset t).vars ⊆ t.vars from h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var _ => simp
    | name _ => simp
    | pk _ => rw [zapLiteral_pk]; split_ifs <;> simp
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      rw [zapLiteral_pair]; split_ifs
      · rw [Term.vars_pair, Term.vars_pair]
        exact Finset.union_subset_union (ih u (by omega)) (ih v (by omega))
      · simp
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      rw [zapLiteral_senc]; split_ifs
      · rw [Term.vars_senc, Term.vars_senc]
        exact Finset.union_subset_union (ih u (by omega)) (ih v (by omega))
      · simp
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      rw [zapLiteral_aenc]; split_ifs
      · rw [Term.vars_aenc, Term.vars_aenc]
        exact ih u (by omega)
      · simp
    | xor ts =>
      rw [zapLiteral_xor]
      refine (Term.vars_nf_subset zero _).trans ?_
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          (Term.xor (l.map (zapLiteral zero Tset))).vars ⊆ (Term.xor l).vars := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, Term.vars_xor_cons]
          exact Finset.union_subset_union (ih a (hl a List.mem_cons_self))
            (iha (fun w hw => hl w (List.mem_cons_of_mem a hw)))
      exact hlist ts (fun w hw => by have := Term.treeSize_lt_xor hw; omega)

theorem isGround_zap {zero : N} {Tset : Finset (Term V N K)} {t : Term V N K}
    (hg : t.IsGround) : (zap zero Tset t).IsGround := by
  simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hg ⊢
  intro x hx; exact hg x (vars_zap_subset zero Tset t hx)

theorem isGround_zapLiteral {zero : N} {Tset : Finset (Term V N K)} {t : Term V N K}
    (hg : t.IsGround) : (zapLiteral zero Tset t).IsGround := by
  simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hg ⊢
  intro x hx; exact hg x (vars_zapLiteral_subset zero Tset t hx)

/-- **Corollary `cor:normintsub` (2)** (`main.tex:555–556`), for repaired `zap`: for any list `ts`
of standard normalized terms, `zap(nf(⊕ ts)) = nf(⊕ (ts.map zap))`. -/
theorem zap_nf_xor (zero : N) (Tset : Finset (Term V N K)) (ts : List (Term V N K))
    (hts : ∀ t ∈ ts, t.IsStandard ∧ Term.IsNormalized zero t) :
    zap zero Tset (Term.nf zero (.xor ts)) = Term.nf zero (.xor (ts.map (zap zero Tset))) := by
  apply Term.func_nf_xor (zero := zero) (f := zap zero Tset)
  · intro M _
    cases M with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp [Term.nf_xor_singleton, (isNormalized_zap zero Tset a).nf_eq]
      | cons b rest => rw [Term.mkMultisetXor_cons_cons, zap_xor]
  · exact hts

/-- **Corollary `cor:normintsub` (2)** (`main.tex:555–556`), for literal `zapLiteral`. -/
theorem zapLiteral_nf_xor (zero : N) (Tset : Finset (Term V N K)) (ts : List (Term V N K))
    (hts : ∀ t ∈ ts, t.IsStandard ∧ Term.IsNormalized zero t) :
    zapLiteral zero Tset (Term.nf zero (.xor ts)) =
      Term.nf zero (.xor (ts.map (zapLiteral zero Tset))) := by
  apply Term.func_nf_xor (zero := zero) (f := zapLiteral zero Tset)
  · intro M _
    cases M with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp [Term.nf_xor_singleton, (isNormalized_zapLiteral zero Tset a).nf_eq]
      | cons b rest => rw [Term.mkMultisetXor_cons_cons, zapLiteral_xor]
  · exact hts

private theorem nfXorSet_append (zero : N) (l₁ l₂ : List (Term V N K)) :
    Term.nfXorSet zero (l₁ ++ l₂) = symmDiff (Term.nfXorSet zero l₁) (Term.nfXorSet zero l₂) := by
  have happ := congrArg (Term.stdFactors zero) (Term.nf_xor_append (zero := zero) l₁ l₂)
  rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor, Term.nfXorSet_cons, Term.nfXorSet_cons,
    Term.nfXorSet_nil, Term.nf_nf, Term.nf_nf,
    Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at happ
  have hbot : symmDiff (Term.nfXorSet zero l₂) ∅ = Term.nfXorSet zero l₂ := symmDiff_bot _
  rw [hbot] at happ
  exact happ

private theorem nfXorSet_sort_stdFactors {zero : N} {a : Term V N K}
    (ha : Term.IsNormalized zero a) :
    Term.nfXorSet zero ((Term.stdFactors zero a).sort (· ≤ ·)) = Term.stdFactors zero a := by
  have hnd : ((Term.stdFactors zero a).sort (· ≤ ·)).Nodup :=
    (Term.stdFactors zero a).sort_nodup (· ≤ ·)
  have hsp : ∀ u ∈ (Term.stdFactors zero a).sort (· ≤ ·),
      u.IsStandard ∧ u ≠ .name zero ∧ Term.IsNormalized zero u := fun u hu => by
    have hmem : u ∈ Term.stdFactors zero (Term.nf zero a) := by
      rw [ha.nf_eq]; exact (Finset.mem_sort _).mp hu
    exact Term.stdFactors_nf_spec hmem
  rw [Term.nfXorSet_of_nodup_standard hnd hsp]
  ext u; simp

private theorem func_nf_xor_of_normalized (zero : N) (f : Term V N K → Term V N K)
    (hf_std : ∀ ts : List (Term V N K), (∀ t ∈ ts, t.IsStandard ∧ Term.IsNormalized zero t) →
      f (Term.nf zero (.xor ts)) = Term.nf zero (.xor (ts.map f)))
    (ts : List (Term V N K)) (hts : ∀ t ∈ ts, Term.IsNormalized zero t) :
    f (Term.nf zero (.xor ts)) = Term.nf zero (.xor (ts.map f)) := by
  let flat := ts.flatMap (fun t => (Term.stdFactors zero t).sort (· ≤ ·))
  have hflat_spec : ∀ u ∈ flat, u.IsStandard ∧ Term.IsNormalized zero u := by
    intro u hu
    rcases List.mem_flatMap.mp hu with ⟨t, ht, hut⟩
    have hmem : u ∈ Term.stdFactors zero (Term.nf zero t) := by
      rw [(hts t ht).nf_eq]; exact (Finset.mem_sort _).mp hut
    exact ⟨(Term.stdFactors_nf_spec hmem).1, (Term.stdFactors_nf_spec hmem).2.2⟩
  have hts_eq_flat : Term.nf zero (.xor ts) = Term.nf zero (.xor flat) := by
    rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
    suffices h : ∀ l : List (Term V N K), (∀ t ∈ l, Term.IsNormalized zero t) →
        Term.nfXorSet zero l =
          Term.nfXorSet zero (l.flatMap (fun t => (Term.stdFactors zero t).sort (· ≤ ·))) from
      h ts hts
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, Term.nfXorSet_cons]
      have ha := hl a List.mem_cons_self
      rw [nfXorSet_append, nfXorSet_sort_stdFactors ha, ha.nf_eq,
        ih (fun t ht => hl t (List.mem_cons_of_mem a ht))]
  rw [hts_eq_flat, hf_std flat hflat_spec]
  rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
  suffices h : ∀ l : List (Term V N K), (∀ t ∈ l, Term.IsNormalized zero t) →
      Term.nfXorSet zero ((l.flatMap (fun t => (Term.stdFactors zero t).sort (· ≤ ·))).map f) =
      Term.nfXorSet zero (l.map f) from h ts hts
  intro l hl
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, Term.nfXorSet_cons]
    have ha := hl a List.mem_cons_self
    rw [nfXorSet_append, ih (fun t ht => hl t (List.mem_cons_of_mem a ht))]
    congr 1
    have ha_mk : a = Term.nf zero (.xor ((Term.stdFactors zero a).sort (· ≤ ·))) := by
      rw [← ha.nf_eq, Term.nf_eq_iff_stdFactors_eq, ha.nf_eq, Term.stdFactors_nf_xor,
        nfXorSet_sort_stdFactors ha]
    have hsp_a : ∀ u ∈ (Term.stdFactors zero a).sort (· ≤ ·),
        u.IsStandard ∧ Term.IsNormalized zero u := fun u hu => by
      have hmem : u ∈ Term.stdFactors zero (Term.nf zero a) := by
        rw [ha.nf_eq]; exact (Finset.mem_sort _).mp hu
      exact ⟨(Term.stdFactors_nf_spec hmem).1, (Term.stdFactors_nf_spec hmem).2.2⟩
    have hfa : f a = Term.nf zero (.xor (((Term.stdFactors zero a).sort (· ≤ ·)).map f)) := by
      conv_lhs => rw [ha_mk]
      exact hf_std _ hsp_a
    rw [hfa, Term.nf_nf, Term.stdFactors_nf_xor]

/-- General `zap` homomorphism on XOR of arbitrary normalized terms (`main.tex:710–720`). -/
theorem zap_nf_xor_of_normalized (zero : N) (Tset : Finset (Term V N K)) (ts : List (Term V N K))
    (hts : ∀ t ∈ ts, Term.IsNormalized zero t) :
    zap zero Tset (Term.nf zero (.xor ts)) = Term.nf zero (.xor (ts.map (zap zero Tset))) :=
  func_nf_xor_of_normalized zero (zap zero Tset) (zap_nf_xor zero Tset) ts hts

/-- General `zapLiteral` homomorphism on XOR of arbitrary normalized terms. -/
theorem zapLiteral_nf_xor_of_normalized (zero : N) (Tset : Finset (Term V N K))
    (ts : List (Term V N K)) (hts : ∀ t ∈ ts, Term.IsNormalized zero t) :
    zapLiteral zero Tset (Term.nf zero (.xor ts)) =
      Term.nf zero (.xor (ts.map (zapLiteral zero Tset))) :=
  func_nf_xor_of_normalized zero (zapLiteral zero Tset) (zapLiteral_nf_xor zero Tset) ts hts

end Zaps

end Papers.arxiv_2506_24072
