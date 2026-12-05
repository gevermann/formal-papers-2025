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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Multiset.Count
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Dolev–Yao Terms with XOR and Canonical Normal Forms

This module formalizes the term algebra, standard/atomic predicates, factor multisets, and
canonical XOR normal forms from Section 1 (`sec:xor`, Table 1) and Lemma `lem:funcnormA`
(`main.tex:531–533`) of R Ramanujam, Vaishnavi Sundararajan, and S P Suresh, *Protocol insecurity
with finitely many sessions and XOR* (`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.Term`: terms built from variables `V`, names `N`, keys `K`, pairing,
  symmetric/asymmetric encryption, and XOR.
* `Papers.arxiv_2506_24072.Term.IsStandard`, `Papers.arxiv_2506_24072.Term.IsAtomic`:
  syntactic term classes.
* `Papers.arxiv_2506_24072.Term.factors`: multiset of standard factors (`fac(t)`).
* `Papers.arxiv_2506_24072.Term.nf`, `Papers.arxiv_2506_24072.Term.IsNormalized`: canonical
  XOR normal form (`nf(t)`).

## Main results

* `Papers.arxiv_2506_24072.Term.nf_nf`: idempotence of normalization.
* `Papers.arxiv_2506_24072.Term.nf_eq_iff_stdFactors_eq`: extensionality for normal forms via
  odd-parity factor sets.
* `Papers.arxiv_2506_24072.Term.mem_stdFactors_nf_iff_odd_count`: equivalence with the
  odd-multiplicity formula of Table 1 (`main.tex:237`).
* `Papers.arxiv_2506_24072.Term.func_nf_xor`: Lemma `lem:funcnormA` (`main.tex:531–533`).
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

/-- Terms of the Dolev–Yao algebra with XOR (`main.tex:209–213`), over variables `V`, names `N`,
and keys `K` (where `K` embeds into `N` via `keyToName : K ↪ N`). -/
inductive Term (V : Type u) (N : Type v) (K : Type w) where
  /-- A variable `x ∈ V`. -/
  | var (x : V)
  /-- An atomic name `m ∈ N` (including `0`, `secret`, agents, and key names). -/
  | name (m : N)
  /-- A public key `pk(k)` for `k ∈ K`. -/
  | pk (k : K)
  /-- A pair `(t₁, t₂)`. -/
  | pair (t₁ t₂ : Term V N K)
  /-- Symmetric encryption `{t₁}_{t₂}`. -/
  | senc (t₁ t₂ : Term V N K)
  /-- Asymmetric encryption `{t}_{pk(k)}` for `k ∈ K`. -/
  | aenc (t : Term V N K) (k : K)
  /-- An XOR term `⊕ M` represented over a finite list of summands. -/
  | xor (ts : List (Term V N K))

namespace Term

variable {V : Type u} {N : Type v} {K : Type w}

/-! ### Structural size and linear order on terms -/

mutual
  /-- Structural tree size of a term (used for well-founded induction). -/
  def treeSize : Term V N K → ℕ
    | .var _ | .name _ | .pk _ => 1
    | .pair u v | .senc u v => 1 + u.treeSize + v.treeSize
    | .aenc u _ => 1 + u.treeSize
    | .xor ts => 1 + treeSizeList ts

  /-- Combined tree size of a list of terms. -/
  def treeSizeList : List (Term V N K) → ℕ
    | [] => 0
    | t :: ts => t.treeSize + treeSizeList ts
end

@[simp] theorem treeSize_var (x : V) : (Term.var (N := N) (K := K) x).treeSize = 1 := by
  simp [treeSize]
@[simp] theorem treeSize_name (m : N) : (Term.name (V := V) (K := K) m).treeSize = 1 := by
  simp [treeSize]
@[simp] theorem treeSize_pk (k : K) : (Term.pk (V := V) (N := N) k).treeSize = 1 := by
  simp [treeSize]
@[simp] theorem treeSize_pair (u v : Term V N K) :
    (Term.pair u v).treeSize = 1 + u.treeSize + v.treeSize := by
  simp [treeSize]
@[simp] theorem treeSize_senc (u v : Term V N K) :
    (Term.senc u v).treeSize = 1 + u.treeSize + v.treeSize := by
  simp [treeSize]
@[simp] theorem treeSize_aenc (u : Term V N K) (k : K) :
    (Term.aenc u k).treeSize = 1 + u.treeSize := by
  simp [treeSize]

theorem treeSize_pos (t : Term V N K) : 0 < t.treeSize := by
  cases t <;> simp only [treeSize] <;> omega

theorem treeSize_lt_xor {t : Term V N K} {ts : List (Term V N K)} (ht : t ∈ ts) :
    t.treeSize < (Term.xor ts).treeSize := by
  suffices h : t.treeSize ≤ treeSizeList ts by simp only [treeSize]; omega
  induction ts with
  | nil => cases ht
  | cons u us ih =>
    simp only [treeSizeList]
    rcases List.mem_cons.mp ht with rfl | hmem
    · omega
    · have := ih hmem; omega

section Cmp
variable [Ord V] [Ord N] [Ord K]

mutual
  /-- Computable total comparison on terms induced by `[Ord V] [Ord N] [Ord K]`. -/
  def cmp : Term V N K → Term V N K → Ordering
    | .var x, .var y => compare x y
    | .var _, _ => .lt
    | _, .var _ => .gt
    | .name m₁, .name m₂ => compare m₁ m₂
    | .name _, _ => .lt
    | _, .name _ => .gt
    | .pk k₁, .pk k₂ => compare k₁ k₂
    | .pk _, _ => .lt
    | _, .pk _ => .gt
    | .pair u₁ v₁, .pair u₂ v₂ => (cmp u₁ u₂).then (cmp v₁ v₂)
    | .pair _ _, _ => .lt
    | _, .pair _ _ => .gt
    | .senc u₁ v₁, .senc u₂ v₂ => (cmp u₁ u₂).then (cmp v₁ v₂)
    | .senc _ _, _ => .lt
    | _, .senc _ _ => .gt
    | .aenc u₁ k₁, .aenc u₂ k₂ => (cmp u₁ u₂).then (compare k₁ k₂)
    | .aenc _ _, _ => .lt
    | _, .aenc _ _ => .gt
    | .xor ts₁, .xor ts₂ => cmpList ts₁ ts₂

  /-- Lexicographic comparison on lists of terms. -/
  def cmpList : List (Term V N K) → List (Term V N K) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | t₁ :: ts₁, t₂ :: ts₂ => (cmp t₁ t₂).then (cmpList ts₁ ts₂)
end

end Cmp

private theorem then_eq_eq {o₁ o₂ : Ordering} :
    o₁.then o₂ = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by
  cases o₁ <;> cases o₂ <;> decide

private theorem then_swap (o₁ o₂ : Ordering) :
    (o₁.then o₂).swap = o₁.swap.then o₂.swap := by
  cases o₁ <;> cases o₂ <;> decide

private theorem then_trans {a₁ b₁ a₂ b₂ a₃ b₃ : Ordering}
    (h₁ : a₁ = .lt → b₁ = .lt → a₃ = .lt)
    (h₁e : a₁ = .eq → b₁ = .lt → a₃ = .lt)
    (h₁e' : a₁ = .lt → b₁ = .eq → a₃ = .lt)
    (h₁ee : a₁ = .eq → b₁ = .eq → a₃ = .eq)
    (h₂ : a₂ = .lt → b₂ = .lt → b₃ = .lt)
    (h_ab : a₁.then a₂ = .lt) (h_bc : b₁.then b₂ = .lt) :
    a₃.then b₃ = .lt := by
  cases ha₁ : a₁ <;> cases hb₁ : b₁ <;> simp_all

private theorem compare_swap_eq {α : Type*} [LinearOrder α] (a b : α) :
    (compare a b).swap = compare b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]; rfl
  · rw [compare_eq_iff_eq.mpr rfl]; rfl
  · rw [compare_gt_iff_gt.mpr h, compare_lt_iff_lt.mpr h]; rfl

section Order
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

private theorem cmp_eq_eq_iff_aux :
    ∀ n (t₁ t₂ : Term V N K), t₁.treeSize ≤ n → (cmp t₁ t₂ = .eq ↔ t₁ = t₂)
  | 0, t₁, _, h => absurd (treeSize_pos t₁) (by omega)
  | n + 1, .var x, .var y, _ => by simp [cmp]
  | n + 1, .name m₁, .name m₂, _ => by simp [cmp]
  | n + 1, .pk k₁, .pk k₂, _ => by simp [cmp]
  | n + 1, .pair u₁ v₁, .pair u₂ v₂, h => by
    simp only [treeSize_pair] at h
    simp only [cmp, then_eq_eq, cmp_eq_eq_iff_aux n u₁ u₂ (by omega),
      cmp_eq_eq_iff_aux n v₁ v₂ (by omega), pair.injEq]
  | n + 1, .senc u₁ v₁, .senc u₂ v₂, h => by
    simp only [treeSize_senc] at h
    simp only [cmp, then_eq_eq, cmp_eq_eq_iff_aux n u₁ u₂ (by omega),
      cmp_eq_eq_iff_aux n v₁ v₂ (by omega), senc.injEq]
  | n + 1, .aenc u₁ k₁, .aenc u₂ k₂, h => by
    simp only [treeSize_aenc] at h
    simp only [cmp, then_eq_eq, cmp_eq_eq_iff_aux n u₁ u₂ (by omega),
      compare_eq_iff_eq, aenc.injEq]
  | n + 1, .xor ts₁, .xor ts₂, h => by
    have hlist : ∀ l₁ l₂ : List (Term V N K),
        (∀ t ∈ l₁, t.treeSize ≤ n) → (cmpList l₁ l₂ = .eq ↔ l₁ = l₂) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ _; cases l₂ <;> simp [cmpList]
      | cons a as ih =>
        intro l₂ hall
        cases l₂ with
        | nil => simp [cmpList]
        | cons b bs =>
          simp only [cmpList, then_eq_eq, List.cons.injEq]
          rw [cmp_eq_eq_iff_aux n a b (hall a List.mem_cons_self),
            ih bs (fun t ht => hall t (List.mem_cons_of_mem a ht))]
    simp only [cmp, xor.injEq]
    exact hlist ts₁ ts₂ (fun t ht => by have := treeSize_lt_xor ht; omega)
  | n + 1, .var _, .name _, _ | n + 1, .var _, .pk _, _ | n + 1, .var _, .pair _ _, _
  | n + 1, .var _, .senc _ _, _ | n + 1, .var _, .aenc _ _, _ | n + 1, .var _, .xor _, _
  | n + 1, .name _, .var _, _ | n + 1, .name _, .pk _, _ | n + 1, .name _, .pair _ _, _
  | n + 1, .name _, .senc _ _, _ | n + 1, .name _, .aenc _ _, _ | n + 1, .name _, .xor _, _
  | n + 1, .pk _, .var _, _ | n + 1, .pk _, .name _, _ | n + 1, .pk _, .pair _ _, _
  | n + 1, .pk _, .senc _ _, _ | n + 1, .pk _, .aenc _ _, _ | n + 1, .pk _, .xor _, _
  | n + 1, .pair _ _, .var _, _ | n + 1, .pair _ _, .name _, _ | n + 1, .pair _ _, .pk _, _
  | n + 1, .pair _ _, .senc _ _, _ | n + 1, .pair _ _, .aenc _ _, _ | n + 1, .pair _ _, .xor _, _
  | n + 1, .senc _ _, .var _, _ | n + 1, .senc _ _, .name _, _ | n + 1, .senc _ _, .pk _, _
  | n + 1, .senc _ _, .pair _ _, _ | n + 1, .senc _ _, .aenc _ _, _ | n + 1, .senc _ _, .xor _, _
  | n + 1, .aenc _ _, .var _, _ | n + 1, .aenc _ _, .name _, _ | n + 1, .aenc _ _, .pk _, _
  | n + 1, .aenc _ _, .pair _ _, _ | n + 1, .aenc _ _, .senc _ _, _ | n + 1, .aenc _ _, .xor _, _
  | n + 1, .xor _, .var _, _ | n + 1, .xor _, .name _, _ | n + 1, .xor _, .pk _, _
  | n + 1, .xor _, .pair _ _, _ | n + 1, .xor _, .senc _ _, _ | n + 1, .xor _, .aenc _ _, _ => by
    simp [cmp]

private theorem cmp_swap_aux :
    ∀ n (t₁ t₂ : Term V N K), t₁.treeSize ≤ n → (cmp t₁ t₂).swap = cmp t₂ t₁
  | 0, t₁, _, h => absurd (treeSize_pos t₁) (by omega)
  | n + 1, .var x, .var y, _ => by simp [cmp, compare_swap_eq]
  | n + 1, .name m₁, .name m₂, _ => by simp [cmp, compare_swap_eq]
  | n + 1, .pk k₁, .pk k₂, _ => by simp [cmp, compare_swap_eq]
  | n + 1, .pair u₁ v₁, .pair u₂ v₂, h => by
    simp only [treeSize_pair] at h
    simp only [cmp, then_swap, cmp_swap_aux n u₁ u₂ (by omega), cmp_swap_aux n v₁ v₂ (by omega)]
  | n + 1, .senc u₁ v₁, .senc u₂ v₂, h => by
    simp only [treeSize_senc] at h
    simp only [cmp, then_swap, cmp_swap_aux n u₁ u₂ (by omega), cmp_swap_aux n v₁ v₂ (by omega)]
  | n + 1, .aenc u₁ k₁, .aenc u₂ k₂, h => by
    simp only [treeSize_aenc] at h
    simp only [cmp, then_swap, cmp_swap_aux n u₁ u₂ (by omega), compare_swap_eq]
  | n + 1, .xor ts₁, .xor ts₂, h => by
    have hlist : ∀ l₁ l₂ : List (Term V N K),
        (∀ t ∈ l₁, t.treeSize ≤ n) → (cmpList l₁ l₂).swap = cmpList l₂ l₁ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ _; cases l₂ <;> rfl
      | cons a as ih =>
        intro l₂ hall
        cases l₂ with
        | nil => rfl
        | cons b bs =>
          simp only [cmpList, then_swap]
          rw [cmp_swap_aux n a b (hall a List.mem_cons_self),
            ih bs (fun t ht => hall t (List.mem_cons_of_mem a ht))]
    exact hlist ts₁ ts₂ (fun t ht => by have := treeSize_lt_xor ht; omega)
  | n + 1, .var _, .name _, _ | n + 1, .var _, .pk _, _ | n + 1, .var _, .pair _ _, _
  | n + 1, .var _, .senc _ _, _ | n + 1, .var _, .aenc _ _, _ | n + 1, .var _, .xor _, _
  | n + 1, .name _, .var _, _ | n + 1, .name _, .pk _, _ | n + 1, .name _, .pair _ _, _
  | n + 1, .name _, .senc _ _, _ | n + 1, .name _, .aenc _ _, _ | n + 1, .name _, .xor _, _
  | n + 1, .pk _, .var _, _ | n + 1, .pk _, .name _, _ | n + 1, .pk _, .pair _ _, _
  | n + 1, .pk _, .senc _ _, _ | n + 1, .pk _, .aenc _ _, _ | n + 1, .pk _, .xor _, _
  | n + 1, .pair _ _, .var _, _ | n + 1, .pair _ _, .name _, _ | n + 1, .pair _ _, .pk _, _
  | n + 1, .pair _ _, .senc _ _, _ | n + 1, .pair _ _, .aenc _ _, _ | n + 1, .pair _ _, .xor _, _
  | n + 1, .senc _ _, .var _, _ | n + 1, .senc _ _, .name _, _ | n + 1, .senc _ _, .pk _, _
  | n + 1, .senc _ _, .pair _ _, _ | n + 1, .senc _ _, .aenc _ _, _ | n + 1, .senc _ _, .xor _, _
  | n + 1, .aenc _ _, .var _, _ | n + 1, .aenc _ _, .name _, _ | n + 1, .aenc _ _, .pk _, _
  | n + 1, .aenc _ _, .pair _ _, _ | n + 1, .aenc _ _, .senc _ _, _ | n + 1, .aenc _ _, .xor _, _
  | n + 1, .xor _, .var _, _ | n + 1, .xor _, .name _, _ | n + 1, .xor _, .pk _, _
  | n + 1, .xor _, .pair _ _, _ | n + 1, .xor _, .senc _ _, _ | n + 1, .xor _, .aenc _ _, _ => rfl

private theorem cmp_eq_eq_iff (t₁ t₂ : Term V N K) : cmp t₁ t₂ = .eq ↔ t₁ = t₂ :=
  cmp_eq_eq_iff_aux t₁.treeSize t₁ t₂ le_rfl

private theorem cmp_swap (t₁ t₂ : Term V N K) : (cmp t₁ t₂).swap = cmp t₂ t₁ :=
  cmp_swap_aux t₁.treeSize t₁ t₂ le_rfl

private theorem cmp_trans_aux :
    ∀ n (t₁ t₂ t₃ : Term V N K), t₁.treeSize ≤ n →
      cmp t₁ t₂ = .lt → cmp t₂ t₃ = .lt → cmp t₁ t₃ = .lt
  | 0, t₁, _, _, h, _, _ => absurd (treeSize_pos t₁) (by omega)
  | n + 1, t₁, t₂, t₃, h, h₁₂, h₂₃ => by
    cases t₁ <;> cases t₂ <;> cases t₃ <;> simp only [cmp] at h₁₂ h₂₃ ⊢
    all_goals try exact absurd h₁₂ (by decide)
    all_goals try exact absurd h₂₃ (by decide)
    · exact Std.TransCmp.lt_trans h₁₂ h₂₃
    · exact Std.TransCmp.lt_trans h₁₂ h₂₃
    · exact Std.TransCmp.lt_trans h₁₂ h₂₃
    · rename_i u₁ v₁ u₂ v₂ u₃ v₃
      simp only [treeSize_pair] at h
      exact then_trans
        (fun a b => cmp_trans_aux n u₁ u₂ u₃ (by omega) a b)
        (fun a b => by rw [(cmp_eq_eq_iff u₁ u₂).mp a]; exact b)
        (fun a b => by rw [← (cmp_eq_eq_iff u₂ u₃).mp b]; exact a)
        (fun a b => by
          rw [(cmp_eq_eq_iff u₁ u₂).mp a, (cmp_eq_eq_iff u₂ u₃).mp b]
          exact (cmp_eq_eq_iff u₃ u₃).mpr rfl)
        (fun a b => cmp_trans_aux n v₁ v₂ v₃ (by omega) a b)
        h₁₂ h₂₃
    · rename_i u₁ v₁ u₂ v₂ u₃ v₃
      simp only [treeSize_senc] at h
      exact then_trans
        (fun a b => cmp_trans_aux n u₁ u₂ u₃ (by omega) a b)
        (fun a b => by rw [(cmp_eq_eq_iff u₁ u₂).mp a]; exact b)
        (fun a b => by rw [← (cmp_eq_eq_iff u₂ u₃).mp b]; exact a)
        (fun a b => by
          rw [(cmp_eq_eq_iff u₁ u₂).mp a, (cmp_eq_eq_iff u₂ u₃).mp b]
          exact (cmp_eq_eq_iff u₃ u₃).mpr rfl)
        (fun a b => cmp_trans_aux n v₁ v₂ v₃ (by omega) a b)
        h₁₂ h₂₃
    · rename_i u₁ k₁ u₂ k₂ u₃ k₃
      simp only [treeSize_aenc] at h
      exact then_trans
        (fun a b => cmp_trans_aux n u₁ u₂ u₃ (by omega) a b)
        (fun a b => by rw [(cmp_eq_eq_iff u₁ u₂).mp a]; exact b)
        (fun a b => by rw [← (cmp_eq_eq_iff u₂ u₃).mp b]; exact a)
        (fun a b => by
          rw [(cmp_eq_eq_iff u₁ u₂).mp a, (cmp_eq_eq_iff u₂ u₃).mp b]
          exact (cmp_eq_eq_iff u₃ u₃).mpr rfl)
        (fun a b => Std.TransCmp.lt_trans a b)
        h₁₂ h₂₃
    · rename_i ts₁ ts₂ ts₃
      have hlist : ∀ l₁ l₂ l₃ : List (Term V N K),
          (∀ t ∈ l₁, t.treeSize ≤ n) →
          cmpList l₁ l₂ = .lt → cmpList l₂ l₃ = .lt → cmpList l₁ l₃ = .lt := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ l₃ _ hl₁₂ hl₂₃
          cases l₂ with
          | nil => simp [cmpList] at hl₁₂
          | cons _ _ =>
            cases l₃ with
            | nil => simp [cmpList] at hl₂₃
            | cons _ _ => rfl
        | cons a as ih =>
          intro l₂ l₃ hall hl₁₂ hl₂₃
          cases l₂ with
          | nil => simp [cmpList] at hl₁₂
          | cons b bs =>
            cases l₃ with
            | nil => simp [cmpList] at hl₂₃
            | cons c cs =>
              simp only [cmpList] at hl₁₂ hl₂₃ ⊢
              exact then_trans
                (fun x y => cmp_trans_aux n a b c (hall a List.mem_cons_self) x y)
                (fun x y => by rw [(cmp_eq_eq_iff a b).mp x]; exact y)
                (fun x y => by rw [← (cmp_eq_eq_iff b c).mp y]; exact x)
                (fun x y => by
                  rw [(cmp_eq_eq_iff a b).mp x, (cmp_eq_eq_iff b c).mp y]
                  exact (cmp_eq_eq_iff c c).mpr rfl)
                (fun x y => ih bs cs (fun t ht => hall t (List.mem_cons_of_mem a ht)) x y)
                hl₁₂ hl₂₃
      exact hlist ts₁ ts₂ ts₃ (fun t ht => by have := treeSize_lt_xor ht; omega) h₁₂ h₂₃

/-- Canonical computable `LinearOrder` on `Term V N K` induced by `[LinearOrder V]`,
`[LinearOrder N]`, and `[LinearOrder K]`, used to select a unique sorted list for XOR normal
forms. -/
instance instLinearOrder : LinearOrder (Term V N K) where
  le a b := cmp a b ≠ .gt
  lt a b := cmp a b = .lt
  le_refl a := by rw [(cmp_eq_eq_iff a a).mpr rfl]; decide
  le_trans a b c hab hbc := by
    cases h₁ : cmp a b with
    | gt => exact absurd h₁ hab
    | eq => rw [(cmp_eq_eq_iff a b).mp h₁]; exact hbc
    | lt =>
      cases h₂ : cmp b c with
      | gt => exact absurd h₂ hbc
      | eq => rw [← (cmp_eq_eq_iff b c).mp h₂, h₁]; decide
      | lt => rw [cmp_trans_aux a.treeSize a b c le_rfl h₁ h₂]; decide
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨by rw [h]; decide, ?_⟩
      intro hba
      have : cmp b a = .gt := by rw [← cmp_swap a b, h]; rfl
      exact hba this
    · rintro ⟨hab, hba⟩
      cases h : cmp a b with
      | lt => rfl
      | gt => exact absurd h hab
      | eq =>
        exfalso
        apply hba
        rw [(cmp_eq_eq_iff a b).mp h, (cmp_eq_eq_iff b b).mpr rfl]
        decide
  le_antisymm a b hab hba := by
    cases h : cmp a b with
    | eq => exact (cmp_eq_eq_iff a b).mp h
    | gt => exact absurd h hab
    | lt =>
      exfalso
      have : cmp b a = .gt := by rw [← cmp_swap a b, h]; rfl
      exact hba this
  le_total a b := by
    cases h : cmp a b with
    | lt => exact Or.inl (by decide)
    | eq => exact Or.inl (by decide)
    | gt =>
      right
      have : cmp b a = .lt := by rw [← cmp_swap a b, h]; rfl
      rw [this]; decide
  toDecidableLE a b := inferInstanceAs (Decidable (cmp a b ≠ .gt))

/-- Constructor rank matching `Term.cmp` (`0` = `var`, …, `6` = `xor`). -/
@[expose] def ctorTag : Term V N K → ℕ
  | .var _ => 0
  | .name _ => 1
  | .pk _ => 2
  | .pair _ _ => 3
  | .senc _ _ => 4
  | .aenc _ _ => 5
  | .xor _ => 6

section
omit [LinearOrder V] [LinearOrder N] [LinearOrder K]
@[simp] theorem ctorTag_var (x : V) : (Term.var (N := N) (K := K) x).ctorTag = 0 := rfl
@[simp] theorem ctorTag_name (m : N) : (Term.name (V := V) (K := K) m).ctorTag = 1 := rfl
@[simp] theorem ctorTag_pk (k : K) : (Term.pk (V := V) (N := N) k).ctorTag = 2 := rfl
@[simp] theorem ctorTag_pair (u v : Term V N K) : (Term.pair u v).ctorTag = 3 := rfl
@[simp] theorem ctorTag_senc (u v : Term V N K) : (Term.senc u v).ctorTag = 4 := rfl
@[simp] theorem ctorTag_aenc (u : Term V N K) (k : K) : (Term.aenc u k).ctorTag = 5 := rfl
@[simp] theorem ctorTag_xor (ts : List (Term V N K)) : (Term.xor ts).ctorTag = 6 := rfl
end

theorem lt_iff_cmp_eq_lt (a b : Term V N K) : a < b ↔ cmp a b = .lt := Iff.rfl

theorem lt_of_ctorTag_lt {a b : Term V N K} (h : a.ctorTag < b.ctorTag) : a < b := by
  cases a <;> cases b <;> simp [ctorTag] at h <;> rfl

theorem lt_iff_ctorTag_lt {a b : Term V N K} (h : a.ctorTag ≠ b.ctorTag) :
    a < b ↔ a.ctorTag < b.ctorTag := by
  constructor
  · intro hab
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact hlt
    · exact absurd (lt_trans hab (lt_of_ctorTag_lt hgt)) (lt_irrefl a)
  · exact lt_of_ctorTag_lt

@[simp] theorem var_lt_var_iff (x y : V) :
    (Term.var (N := N) (K := K) x) < .var y ↔ x < y := by
  change cmp (.var x) (.var y) = .lt ↔ x < y
  simp [cmp, compare_lt_iff_lt]

@[simp] theorem name_lt_name_iff (a b : N) :
    (Term.name (V := V) (K := K) a) < .name b ↔ a < b := by
  change cmp (.name a) (.name b) = .lt ↔ a < b
  simp [cmp, compare_lt_iff_lt]

@[simp] theorem pk_lt_pk_iff (k₁ k₂ : K) :
    (Term.pk (V := V) (N := N) k₁) < .pk k₂ ↔ k₁ < k₂ := by
  change cmp (.pk k₁) (.pk k₂) = .lt ↔ k₁ < k₂
  simp [cmp, compare_lt_iff_lt]

@[simp] theorem pair_lt_pair_iff (u₁ v₁ u₂ v₂ : Term V N K) :
    Term.pair u₁ v₁ < .pair u₂ v₂ ↔ u₁ < u₂ ∨ (u₁ = u₂ ∧ v₁ < v₂) := by
  change (cmp u₁ u₂).then (cmp v₁ v₂) = .lt ↔ cmp u₁ u₂ = .lt ∨ (u₁ = u₂ ∧ cmp v₁ v₂ = .lt)
  cases h : cmp u₁ u₂ with
  | lt => simp
  | eq => simp [(cmp_eq_eq_iff u₁ u₂).mp h]
  | gt =>
    have hne : u₁ ≠ u₂ := fun heq => by
      have : cmp u₁ u₂ = .eq := (cmp_eq_eq_iff u₁ u₂).mpr heq
      rw [h] at this; cases this
    simp [hne]

@[simp] theorem senc_lt_senc_iff (u₁ v₁ u₂ v₂ : Term V N K) :
    Term.senc u₁ v₁ < .senc u₂ v₂ ↔ u₁ < u₂ ∨ (u₁ = u₂ ∧ v₁ < v₂) := by
  change (cmp u₁ u₂).then (cmp v₁ v₂) = .lt ↔ cmp u₁ u₂ = .lt ∨ (u₁ = u₂ ∧ cmp v₁ v₂ = .lt)
  cases h : cmp u₁ u₂ with
  | lt => simp
  | eq => simp [(cmp_eq_eq_iff u₁ u₂).mp h]
  | gt =>
    have hne : u₁ ≠ u₂ := fun heq => by
      have : cmp u₁ u₂ = .eq := (cmp_eq_eq_iff u₁ u₂).mpr heq
      rw [h] at this; cases this
    simp [hne]

@[simp] theorem aenc_lt_aenc_iff (u₁ u₂ : Term V N K) (k₁ k₂ : K) :
    Term.aenc u₁ k₁ < .aenc u₂ k₂ ↔ u₁ < u₂ ∨ (u₁ = u₂ ∧ k₁ < k₂) := by
  change (cmp u₁ u₂).then (compare k₁ k₂) = .lt ↔ cmp u₁ u₂ = .lt ∨ (u₁ = u₂ ∧ k₁ < k₂)
  cases h : cmp u₁ u₂ with
  | lt => simp
  | eq => simp [(cmp_eq_eq_iff u₁ u₂).mp h, compare_lt_iff_lt]
  | gt =>
    have hne : u₁ ≠ u₂ := fun heq => by
      have : cmp u₁ u₂ = .eq := (cmp_eq_eq_iff u₁ u₂).mpr heq
      rw [h] at this; cases this
    simp [hne]

theorem xor_lt_xor_iff (l₁ l₂ : List (Term V N K)) :
    Term.xor l₁ < .xor l₂ ↔ List.Lex (· < ·) l₁ l₂ := by
  change cmpList l₁ l₂ = .lt ↔ List.Lex (· < ·) l₁ l₂
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [cmpList]
    | cons _ _ => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons a as ih =>
    cases l₂ with
    | nil =>
      constructor
      · intro h; simp [cmpList] at h
      · intro h; cases h
    | cons b bs =>
      change (cmp a b).then (cmpList as bs) = .lt ↔ List.Lex (· < ·) (a :: as) (b :: bs)
      cases h : cmp a b with
      | lt =>
        exact ⟨fun _ => .rel h, fun _ => rfl⟩
      | eq =>
        have hab : a = b := (cmp_eq_eq_iff a b).mp h
        subst hab
        change cmpList as bs = .lt ↔ List.Lex (· < ·) (a :: as) (a :: bs)
        rw [ih]
        constructor
        · exact .cons
        · intro hlex
          cases hlex with
          | rel hlt => exact absurd hlt (lt_irrefl a)
          | cons htail => exact htail
      | gt =>
        have hba : b < a := by change cmp b a = .lt; rw [← cmp_swap a b, h]; rfl
        constructor
        · intro hlt; cases hlt
        · intro hlex
          cases hlex with
          | rel hlt => exact absurd (lt_trans hlt hba) (lt_irrefl a)
          | cons _ => exact absurd hba (lt_irrefl a)

end Order

/-! ### Standard terms, atomic terms, and factors -/

/-- A term is *standard* if it is not of the form `⊕ M` (`main.tex:213`). -/
@[expose] def IsStandard : Term V N K → Prop
  | .xor _ => False
  | _ => True

instance instDecidableIsStandard (t : Term V N K) : Decidable t.IsStandard :=
  match t with
  | .xor _ => isFalse not_false
  | .var _ | .name _ | .pk _ | .pair _ _ | .senc _ _ | .aenc _ _ => isTrue trivial

@[simp] theorem isStandard_var (x : V) : (Term.var (N := N) (K := K) x).IsStandard := trivial
@[simp] theorem isStandard_name (m : N) : (Term.name (V := V) (K := K) m).IsStandard := trivial
@[simp] theorem isStandard_pk (k : K) : (Term.pk (V := V) (N := N) k).IsStandard := trivial
@[simp] theorem isStandard_pair (u v : Term V N K) : (Term.pair u v).IsStandard := trivial
@[simp] theorem isStandard_senc (u v : Term V N K) : (Term.senc u v).IsStandard := trivial
@[simp] theorem isStandard_aenc (u : Term V N K) (k : K) : (Term.aenc u k).IsStandard := trivial
@[simp] theorem not_isStandard_xor (ts : List (Term V N K)) : ¬ (Term.xor ts).IsStandard :=
  not_false

/-- A term is *atomic* if it is a variable or a name (`main.tex:209, 241`). -/
@[expose] def IsAtomic : Term V N K → Prop
  | .var _ | .name _ => True
  | _ => False

instance instDecidableIsAtomic (t : Term V N K) : Decidable t.IsAtomic :=
  match t with
  | .var _ | .name _ => isTrue trivial
  | .pk _ | .pair _ _ | .senc _ _ | .aenc _ _ | .xor _ => isFalse not_false

@[simp] theorem isAtomic_var (x : V) : (Term.var (N := N) (K := K) x).IsAtomic := trivial
@[simp] theorem isAtomic_name (m : N) : (Term.name (V := V) (K := K) m).IsAtomic := trivial
@[simp] theorem not_isAtomic_pk (k : K) : ¬ (Term.pk (V := V) (N := N) k).IsAtomic := not_false
@[simp] theorem not_isAtomic_pair (u v : Term V N K) : ¬ (Term.pair u v).IsAtomic := not_false
@[simp] theorem not_isAtomic_senc (u v : Term V N K) : ¬ (Term.senc u v).IsAtomic := not_false
@[simp] theorem not_isAtomic_aenc (u : Term V N K) (k : K) : ¬ (Term.aenc u k).IsAtomic :=
  not_false
@[simp] theorem not_isAtomic_xor (ts : List (Term V N K)) : ¬ (Term.xor ts).IsAtomic := not_false

mutual
  /-- The multiset of standard factors `fac(t)` of a term `t` (`main.tex:215–221`). -/
  def factors : Term V N K → Multiset (Term V N K)
    | .xor ts => factorsList ts
    | t => {t}

  /-- Combined multiset of factors of a list of terms. -/
  def factorsList : List (Term V N K) → Multiset (Term V N K)
    | [] => 0
    | t :: ts => factors t + factorsList ts
end

@[simp] theorem factors_var (x : V) :
    (Term.var (N := N) (K := K) x).factors = {.var x} := by simp [factors]
@[simp] theorem factors_name (m : N) :
    (Term.name (V := V) (K := K) m).factors = {.name m} := by simp [factors]
@[simp] theorem factors_pk (k : K) :
    (Term.pk (V := V) (N := N) k).factors = {.pk k} := by simp [factors]
@[simp] theorem factors_pair (u v : Term V N K) :
    (Term.pair u v).factors = {.pair u v} := by simp [factors]
@[simp] theorem factors_senc (u v : Term V N K) :
    (Term.senc u v).factors = {.senc u v} := by simp [factors]
@[simp] theorem factors_aenc (u : Term V N K) (k : K) :
    (Term.aenc u k).factors = {.aenc u k} := by simp [factors]
@[simp] theorem factors_xor (ts : List (Term V N K)) :
    (Term.xor ts).factors = factorsList ts := by simp [factors]
@[simp] theorem factorsList_nil :
    factorsList ([] : List (Term V N K)) = 0 := by simp [factorsList]
@[simp] theorem factorsList_cons (t : Term V N K) (ts : List (Term V N K)) :
    factorsList (t :: ts) = t.factors + factorsList ts := by simp [factorsList]

theorem factors_of_isStandard {t : Term V N K} (ht : t.IsStandard) : t.factors = {t} := by
  cases t <;> simp_all [IsStandard, factors]

theorem factors_xor_nil : (Term.xor ([] : List (Term V N K))).factors = 0 := by
  simp [factors, factorsList]

theorem factors_xor_cons (t : Term V N K) (ts : List (Term V N K)) :
    (Term.xor (t :: ts)).factors = t.factors + (Term.xor ts).factors := by
  simp [factors, factorsList]

theorem factors_xor_append (ts₁ ts₂ : List (Term V N K)) :
    (Term.xor (ts₁ ++ ts₂)).factors = (Term.xor ts₁).factors + (Term.xor ts₂).factors := by
  induction ts₁ with
  | nil => simp
  | cons t ts ih =>
    rw [List.cons_append, factors_xor_cons, factors_xor_cons, ih, add_assoc]

theorem isStandard_of_mem_factors {t u : Term V N K} (hu : u ∈ t.factors) : u.IsStandard := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n → ∀ u ∈ t.factors, u.IsStandard from
    h t.treeSize t le_rfl u hu
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht u hu
    cases t with
    | xor ts =>
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          u ∈ factorsList l → u.IsStandard := by
        intro l hl hm
        induction l with
        | nil => simp [factorsList] at hm
        | cons w ws ihw =>
          simp only [factorsList, Multiset.mem_add] at hm
          rcases hm with hw | hws
          · exact ih w (hl w List.mem_cons_self) u hw
          · exact ihw (fun a ha => hl a (List.mem_cons_of_mem w ha)) hws
      exact hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega) hu
    | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      simp only [factors, Multiset.mem_singleton] at hu
      subst hu; simp [IsStandard]

theorem factors_xor_of_standard {ts : List (Term V N K)}
    (hs : ∀ u ∈ ts, u.IsStandard) : (Term.xor ts).factors = ↑ts := by
  induction ts with
  | nil => exact factors_xor_nil
  | cons u us ih =>
    rw [factors_xor_cons, factors_of_isStandard (hs u List.mem_cons_self),
      ih (fun w hw => hs w (List.mem_cons_of_mem u hw))]
    rfl

theorem treeSize_le_of_mem_factors {t u : Term V N K} (hu : u ∈ t.factors) :
    u.treeSize ≤ t.treeSize := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n → ∀ u ∈ t.factors, u.treeSize ≤ t.treeSize from
    h t.treeSize t le_rfl u hu
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht u hu
    cases t with
    | xor ts =>
      have hfl : ∀ l : List (Term V N K), (∀ a ∈ l, a.treeSize ≤ n) →
          u ∈ factorsList l → u.treeSize ≤ treeSizeList l := by
        intro l hl hm
        induction l with
        | nil => simp [factorsList] at hm
        | cons a as iha =>
          simp only [factorsList, Multiset.mem_add] at hm
          simp only [treeSizeList]
          rcases hm with hfa | hfas
          · have := ih a (hl a List.mem_cons_self) u hfa; omega
          · have := iha (fun b hb => hl b (List.mem_cons_of_mem a hb)) hfas; omega
      have := hfl ts (fun a ha => by have := treeSize_lt_xor ha; omega) hu
      simp only [treeSize]; omega
    | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      simp only [factors, Multiset.mem_singleton] at hu; subst hu; exact le_rfl

theorem treeSize_lt_xor_of_mem_factors {ts : List (Term V N K)} {u : Term V N K}
    (hu : u ∈ (Term.xor ts).factors) : u.treeSize < (Term.xor ts).treeSize := by
  suffices h : u.treeSize ≤ treeSizeList ts by simp only [treeSize]; omega
  induction ts with
  | nil => simp at hu
  | cons a as ih =>
    rw [factors_xor_cons] at hu
    simp only [Multiset.mem_add] at hu
    simp only [treeSizeList]
    rcases hu with ha | has
    · have := treeSize_le_of_mem_factors ha; omega
    · have := ih has; omega

/-! ### Canonical XOR normal forms (Table 1, `main.tex:223–243`) -/

section Normalize
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

/-- Construct the canonical normalized XOR term from a finite set of distinct standard nonzero
normalized factors: `∅ ↦ 0`, `{u} ↦ u`, and larger sets to `xor (s.sort (· ≤ ·))`
(`main.tex:213, 237`). -/
def mkXor (zero : N) (s : Finset (Term V N K)) : Term V N K :=
  match s.sort (· ≤ ·) with
  | [] => .name zero
  | [u] => u
  | l => .xor l

mutual
  /-- The `Finset` of standard nonzero summands appearing with odd multiplicity in a term (without
  re-normalizing inner constructors). -/
  def stdFactors (zero : N) : Term V N K → Finset (Term V N K)
    | .name m => if m = zero then ∅ else {.name m}
    | .xor ts => stdFactorsList zero ts
    | t => {t}

  /-- Symmetric-difference fold of `stdFactors` over a list. -/
  def stdFactorsList (zero : N) : List (Term V N K) → Finset (Term V N K)
    | [] => ∅
    | t :: ts => symmDiff (stdFactors zero t) (stdFactorsList zero ts)
end

mutual
  /-- Canonical XOR normal form `nf(t)` (`main.tex:223–243`, Table 1). -/
  def nf (zero : N) : Term V N K → Term V N K
    | .var x => .var x
    | .name m => .name m
    | .pk k => .pk k
    | .pair u v => .pair (nf zero u) (nf zero v)
    | .senc u v => .senc (nf zero u) (nf zero v)
    | .aenc u k => .aenc (nf zero u) k
    | .xor ts => mkXor zero (nfXorSet zero ts)

  /-- The odd-parity finite set of nonzero normalized standard factors of a list of terms. -/
  def nfXorSet (zero : N) : List (Term V N K) → Finset (Term V N K)
    | [] => ∅
    | t :: ts => symmDiff (stdFactors zero (nf zero t)) (nfXorSet zero ts)
end

/-- A term is *normalized* if `nf zero t = t` (`main.tex:223`). -/
@[expose] def IsNormalized (zero : N) (t : Term V N K) : Prop :=
  nf zero t = t

instance instDecidableIsNormalized (zero : N) (t : Term V N K) :
    Decidable (IsNormalized zero t) :=
  inferInstanceAs (Decidable (nf zero t = t))

theorem IsNormalized.nf_eq {zero : N} {t : Term V N K} (h : IsNormalized zero t) :
    nf zero t = t := h

theorem isNormalized_iff {zero : N} {t : Term V N K} :
    IsNormalized zero t ↔ nf zero t = t := Iff.rfl

theorem isNormalized_pair_iff {zero : N} {u v : Term V N K} :
    IsNormalized zero (.pair u v) ↔ IsNormalized zero u ∧ IsNormalized zero v := by
  simp [IsNormalized, nf]

theorem isNormalized_senc_iff {zero : N} {u v : Term V N K} :
    IsNormalized zero (.senc u v) ↔ IsNormalized zero u ∧ IsNormalized zero v := by
  simp [IsNormalized, nf]

theorem isNormalized_aenc_iff {zero : N} {u : Term V N K} {k : K} :
    IsNormalized zero (.aenc u k) ↔ IsNormalized zero u := by
  simp [IsNormalized, nf]

@[simp] theorem nf_var (zero : N) (x : V) :
    nf zero (Term.var (N := N) (K := K) x) = .var x := by simp [nf]
@[simp] theorem nf_name (zero : N) (m : N) :
    nf zero (Term.name (V := V) (K := K) m) = .name m := by simp [nf]
@[simp] theorem nf_pk (zero : N) (k : K) :
    nf zero (Term.pk (V := V) (N := N) k) = .pk k := by simp [nf]
@[simp] theorem nf_pair (zero : N) (u v : Term V N K) :
    nf zero (Term.pair u v) = .pair (nf zero u) (nf zero v) := by simp [nf]
@[simp] theorem nf_senc (zero : N) (u v : Term V N K) :
    nf zero (Term.senc u v) = .senc (nf zero u) (nf zero v) := by simp [nf]
@[simp] theorem nf_aenc (zero : N) (u : Term V N K) (k : K) :
    nf zero (Term.aenc u k) = .aenc (nf zero u) k := by simp [nf]
@[simp] theorem nf_xor_nil (zero : N) :
    nf zero (Term.xor ([] : List (Term V N K))) = .name zero := by
  simp [nf, nfXorSet, mkXor]

theorem isNormalized_var (zero : N) (x : V) :
    IsNormalized zero (Term.var (N := N) (K := K) x) := nf_var zero x
theorem isNormalized_name (zero : N) (m : N) :
    IsNormalized zero (Term.name (V := V) (K := K) m) := nf_name zero m
theorem isNormalized_pk (zero : N) (k : K) :
    IsNormalized zero (Term.pk (V := V) (N := N) k) := nf_pk zero k

@[simp] theorem mkXor_empty (zero : N) :
    mkXor zero (∅ : Finset (Term V N K)) = .name zero := by
  simp [mkXor]

@[simp] theorem mkXor_singleton (zero : N) (u : Term V N K) :
    mkXor zero ({u} : Finset (Term V N K)) = u := by
  simp [mkXor]

theorem mkXor_of_card_ge_two {zero : N} {s : Finset (Term V N K)} (hs : 2 ≤ s.card) :
    mkXor zero s = .xor (s.sort (· ≤ ·)) := by
  have hlen : 2 ≤ (s.sort (· ≤ ·)).length := by simpa [Finset.length_sort] using hs
  unfold mkXor
  match h : s.sort (· ≤ ·) with
  | [] => simp [h] at hlen
  | [_] => simp [h] at hlen
  | _ :: _ :: _ => rfl

theorem stdFactors_of_standard_ne_zero {zero : N} {t : Term V N K}
    (hs : t.IsStandard) (hz : t ≠ .name zero) : stdFactors zero t = {t} := by
  cases t with
  | name m =>
    have hm : m ≠ zero := fun h => hz (congrArg Term.name h)
    simp [stdFactors, hm]
  | xor _ => exact absurd hs not_false
  | var _ | pk _ | pair _ _ | senc _ _ | aenc _ _ => simp [stdFactors]

@[simp] theorem stdFactors_var (zero : N) (x : V) :
    stdFactors zero (Term.var (N := N) (K := K) x) = {.var x} := by simp [stdFactors]
@[simp] theorem stdFactors_name (zero : N) (m : N) :
    stdFactors zero (Term.name (V := V) (K := K) m) = if m = zero then ∅ else {.name m} := by
  simp [stdFactors]
@[simp] theorem stdFactors_pk (zero : N) (k : K) :
    stdFactors zero (Term.pk (V := V) (N := N) k) = {.pk k} := by simp [stdFactors]
@[simp] theorem stdFactors_pair (zero : N) (u v : Term V N K) :
    stdFactors zero (Term.pair u v) = {.pair u v} := by simp [stdFactors]
@[simp] theorem stdFactors_senc (zero : N) (u v : Term V N K) :
    stdFactors zero (Term.senc u v) = {.senc u v} := by simp [stdFactors]
@[simp] theorem stdFactors_aenc (zero : N) (u : Term V N K) (k : K) :
    stdFactors zero (Term.aenc u k) = {.aenc u k} := by simp [stdFactors]
theorem stdFactors_name_zero (zero : N) :
    stdFactors zero (Term.name (V := V) (K := K) zero) = ∅ := by
  simp [stdFactors]

theorem nf_xor (zero : N) (ts : List (Term V N K)) :
    nf zero (.xor ts) = mkXor zero (nfXorSet zero ts) := by simp [nf]

private theorem finset_empty_symmDiff {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff (∅ : Finset α) s = s := by
  change symmDiff ⊥ s = s
  exact bot_symmDiff s

private theorem finset_symmDiff_empty {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff s (∅ : Finset α) = s := by
  change symmDiff s ⊥ = s
  exact symmDiff_bot s

private theorem stdFactorsList_eq_toFinset {zero : N} {l : List (Term V N K)}
    (hnd : l.Nodup) (hs : ∀ u ∈ l, u.IsStandard ∧ u ≠ .name zero) :
    stdFactorsList zero l = l.toFinset := by
  induction l with
  | nil => simp [stdFactorsList]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha := hs a List.mem_cons_self
    have has := ih hnd.2 (fun u hu => hs u (List.mem_cons_of_mem a hu))
    simp only [stdFactorsList, stdFactors_of_standard_ne_zero ha.1 ha.2, has, List.toFinset_cons]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨hx, _⟩)
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl ⟨rfl, hnd.1⟩
      · exact Or.inr ⟨hx, fun h => hnd.1 (h ▸ hx)⟩

theorem stdFactors_mkXor {zero : N} {s : Finset (Term V N K)}
    (hs : ∀ u ∈ s, u.IsStandard ∧ u ≠ .name zero) :
    stdFactors zero (mkXor zero s) = s := by
  unfold mkXor
  generalize hl : s.sort (· ≤ ·) = l
  have hmem : ∀ u, u ∈ l ↔ u ∈ s := fun u => by rw [← hl, Finset.mem_sort]
  have hnd : l.Nodup := hl ▸ s.sort_nodup (· ≤ ·)
  match l with
  | [] =>
    have hsempty : s = ∅ := by
      ext u
      simpa using (hmem u).symm
    simp [hsempty]
  | [u] =>
    have hus : s = {u} := by
      ext w
      simpa using (hmem w).symm
    have hu := hs u (by rw [hus]; exact Finset.mem_singleton_self u)
    rw [hus, stdFactors_of_standard_ne_zero hu.1 hu.2]
  | a :: b :: rest =>
    change stdFactorsList zero (a :: b :: rest) = s
    rw [stdFactorsList_eq_toFinset hnd (fun u hu => hs u ((hmem u).mp hu))]
    ext u
    rw [List.mem_toFinset]
    exact hmem u

theorem nfXorSet_of_nodup_standard {zero : N} {l : List (Term V N K)}
    (hnd : l.Nodup) (hs : ∀ u ∈ l, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u) :
    nfXorSet zero l = l.toFinset := by
  induction l with
  | nil => simp [nfXorSet]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha := hs a List.mem_cons_self
    have has := ih hnd.2 (fun u hu => hs u (List.mem_cons_of_mem a hu))
    simp only [nfXorSet, ha.2.2.nf_eq, stdFactors_of_standard_ne_zero ha.1 ha.2.1, has,
      List.toFinset_cons]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨hx, _⟩)
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl ⟨rfl, hnd.1⟩
      · exact Or.inr ⟨hx, fun h => hnd.1 (h ▸ hx)⟩

theorem isNormalized_mkXor {zero : N} {s : Finset (Term V N K)}
    (hs : ∀ u ∈ s, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u) :
    IsNormalized zero (mkXor zero s) := by
  unfold mkXor
  generalize hl : s.sort (· ≤ ·) = l
  have hmem : ∀ u, u ∈ l ↔ u ∈ s := fun u => by rw [← hl, Finset.mem_sort]
  have hnd : l.Nodup := hl ▸ s.sort_nodup (· ≤ ·)
  match l with
  | [] => exact isNormalized_name zero zero
  | [u] => exact (hs u ((hmem u).mp List.mem_cons_self)).2.2
  | a :: b :: rest =>
    change mkXor zero (nfXorSet zero (a :: b :: rest)) = .xor (a :: b :: rest)
    rw [nfXorSet_of_nodup_standard hnd (fun u hu => hs u ((hmem u).mp hu))]
    have hset : (a :: b :: rest).toFinset = s := by
      ext u
      rw [List.mem_toFinset]
      exact hmem u
    rw [hset]
    unfold mkXor
    rw [hl]

private theorem nf_spec_aux (zero : N) :
    ∀ n (t : Term V N K), t.treeSize ≤ n →
      IsNormalized zero (nf zero t) ∧
      ∀ u ∈ stdFactors zero (nf zero t), u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u
  | 0, t, h => absurd (treeSize_pos t) (by omega)
  | n + 1, .var x, _ =>
    ⟨isNormalized_var zero x, fun u hu => by
      simp only [nf_var, stdFactors, Finset.mem_singleton] at hu
      subst hu; exact ⟨trivial, by simp, isNormalized_var zero x⟩⟩
  | n + 1, .name m, _ =>
    ⟨isNormalized_name zero m, fun u hu => by
      simp only [nf_name, stdFactors] at hu
      split_ifs at hu with hm
      · simp at hu
      · simp only [Finset.mem_singleton] at hu
        subst hu; exact ⟨trivial, fun h => hm (Term.name.inj h), isNormalized_name zero m⟩⟩
  | n + 1, .pk k, _ =>
    ⟨isNormalized_pk zero k, fun u hu => by
      simp only [nf_pk, stdFactors, Finset.mem_singleton] at hu
      subst hu; exact ⟨trivial, by simp, isNormalized_pk zero k⟩⟩
  | n + 1, .pair a b, h => by
    simp only [treeSize_pair] at h
    have ha := (nf_spec_aux zero n a (by omega)).1
    have hb := (nf_spec_aux zero n b (by omega)).1
    have hnorm : IsNormalized zero (nf zero (.pair a b)) := by
      simp only [IsNormalized, nf_pair, ha.nf_eq, hb.nf_eq]
    refine ⟨hnorm, fun u hu => ?_⟩
    simp only [nf_pair, stdFactors, Finset.mem_singleton] at hu
    subst hu; exact ⟨trivial, by simp, hnorm⟩
  | n + 1, .senc a b, h => by
    simp only [treeSize_senc] at h
    have ha := (nf_spec_aux zero n a (by omega)).1
    have hb := (nf_spec_aux zero n b (by omega)).1
    have hnorm : IsNormalized zero (nf zero (.senc a b)) := by
      simp only [IsNormalized, nf_senc, ha.nf_eq, hb.nf_eq]
    refine ⟨hnorm, fun u hu => ?_⟩
    simp only [nf_senc, stdFactors, Finset.mem_singleton] at hu
    subst hu; exact ⟨trivial, by simp, hnorm⟩
  | n + 1, .aenc a k, h => by
    simp only [treeSize_aenc] at h
    have ha := (nf_spec_aux zero n a (by omega)).1
    have hnorm : IsNormalized zero (nf zero (.aenc a k)) := by
      simp only [IsNormalized, nf_aenc, ha.nf_eq]
    refine ⟨hnorm, fun u hu => ?_⟩
    simp only [nf_aenc, stdFactors, Finset.mem_singleton] at hu
    subst hu; exact ⟨trivial, by simp, hnorm⟩
  | n + 1, .xor ts, h => by
    have hset : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
        ∀ u ∈ nfXorSet zero l, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u := by
      intro l hl u hu
      induction l with
      | nil => simp [nfXorSet] at hu
      | cons w ws ih =>
        simp only [nfXorSet, Finset.mem_symmDiff] at hu
        rcases hu with ⟨hw, _⟩ | ⟨hws, _⟩
        · exact (nf_spec_aux zero n w (hl w List.mem_cons_self)).2 u hw
        · exact ih (fun a ha => hl a (List.mem_cons_of_mem w ha)) hws
    have hts := hset ts (fun w hw => by have := treeSize_lt_xor hw; omega)
    refine ⟨isNormalized_mkXor hts, ?_⟩
    change ∀ u ∈ stdFactors zero (mkXor zero (nfXorSet zero ts)), _
    rw [stdFactors_mkXor (fun u hu => ⟨(hts u hu).1, (hts u hu).2.1⟩)]
    exact hts

/-- Normalization is idempotent (`nf(nf(t)) = nf(t)`). -/
@[simp] theorem nf_nf (zero : N) (t : Term V N K) : nf zero (nf zero t) = nf zero t :=
  (nf_spec_aux zero t.treeSize t le_rfl).1.nf_eq

/-- Every term's normal form is normalized. -/
theorem isNormalized_nf (zero : N) (t : Term V N K) : IsNormalized zero (nf zero t) :=
  nf_nf zero t

/-- Every factor in `stdFactors zero (nf zero t)` is standard, nonzero, and normalized. -/
theorem stdFactors_nf_spec {zero : N} {t u : Term V N K}
    (hu : u ∈ stdFactors zero (nf zero t)) :
    u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u :=
  (nf_spec_aux zero t.treeSize t le_rfl).2 u hu

/-- `stdFactors` of a normalized XOR equals `nfXorSet`. -/
theorem stdFactors_nf_xor (zero : N) (ts : List (Term V N K)) :
    stdFactors zero (nf zero (.xor ts)) = nfXorSet zero ts := by
  change stdFactors zero (mkXor zero (nfXorSet zero ts)) = nfXorSet zero ts
  apply stdFactors_mkXor
  intro u hu
  induction ts with
  | nil => simp [nfXorSet] at hu
  | cons w ws ih =>
    simp only [nfXorSet, Finset.mem_symmDiff] at hu
    rcases hu with ⟨hw, _⟩ | ⟨hws, _⟩
    · exact ⟨(stdFactors_nf_spec hw).1, (stdFactors_nf_spec hw).2.1⟩
    · exact ih hws

/-- Every normalized term is reconstructed by `mkXor` from its `stdFactors`. -/
theorem mkXor_stdFactors_of_isNormalized {zero : N} {t : Term V N K}
    (ht : IsNormalized zero t) : mkXor zero (stdFactors zero t) = t := by
  cases t with
  | var x => simp [stdFactors]
  | name m =>
    by_cases hm : m = zero
    · subst hm; simp
    · simp [stdFactors, hm]
  | pk k => simp [stdFactors]
  | pair u v => simp [stdFactors]
  | senc u v => simp [stdFactors]
  | aenc u k => simp [stdFactors]
  | xor ts =>
    have h1 : stdFactors zero (.xor ts) = nfXorSet zero ts := by
      rw [← ht.nf_eq]; exact stdFactors_nf_xor zero ts
    rw [h1]
    exact ht.nf_eq

/-- Extensionality for normal forms: two terms have the same normal form iff they have the same
odd-parity factor sets. -/
theorem nf_eq_iff_stdFactors_eq {zero : N} {t₁ t₂ : Term V N K} :
    nf zero t₁ = nf zero t₂ ↔ stdFactors zero (nf zero t₁) = stdFactors zero (nf zero t₂) := by
  constructor
  · intro h; rw [h]
  · intro h
    rw [← mkXor_stdFactors_of_isNormalized (isNormalized_nf zero t₁),
      ← mkXor_stdFactors_of_isNormalized (isNormalized_nf zero t₂), h]

@[simp] theorem nfXorSet_nil (zero : N) :
    nfXorSet zero ([] : List (Term V N K)) = ∅ := by simp [nfXorSet]

@[simp] theorem nfXorSet_cons (zero : N) (t : Term V N K) (ts : List (Term V N K)) :
    nfXorSet zero (t :: ts) = symmDiff (stdFactors zero (nf zero t)) (nfXorSet zero ts) := by
  simp [nfXorSet]

theorem nfXorSet_append (zero : N) (ts₁ ts₂ : List (Term V N K)) :
    nfXorSet zero (ts₁ ++ ts₂) = symmDiff (nfXorSet zero ts₁) (nfXorSet zero ts₂) := by
  induction ts₁ with
  | nil => simp [nfXorSet_nil, finset_empty_symmDiff]
  | cons t ts ih => simp [nfXorSet_cons, ih, symmDiff_assoc]

theorem nf_xor_map_nf (zero : N) (ts : List (Term V N K)) :
    nf zero (.xor (ts.map (nf zero))) = nf zero (.xor ts) := by
  rw [nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [nfXorSet_cons, ih]

theorem nf_xor_singleton (zero : N) (t : Term V N K) :
    nf zero (.xor [t]) = nf zero t := by
  rw [nf_eq_iff_stdFactors_eq, stdFactors_nf_xor]
  simp [nfXorSet_cons, nfXorSet_nil, finset_symmDiff_empty]

theorem nf_xor_perm {zero : N} {ts₁ ts₂ : List (Term V N K)} (h : ts₁.Perm ts₂) :
    nf zero (.xor ts₁) = nf zero (.xor ts₂) := by
  rw [nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
  induction h with
  | nil => rfl
  | cons x _ ih => simp [nfXorSet_cons, ih]
  | swap x y l =>
    simp only [nfXorSet_cons]
    rw [← symmDiff_assoc, symmDiff_comm (stdFactors zero (nf zero y)), symmDiff_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem nf_xor_pair_self (zero : N) (t : Term V N K) :
    nf zero (.xor [t, t]) = .name zero := by
  rw [← nf_name zero zero, nf_eq_iff_stdFactors_eq, stdFactors_nf_xor]
  simp [nfXorSet_cons, nfXorSet_nil, finset_symmDiff_empty]

theorem nf_xor_append (zero : N) (ts₁ ts₂ : List (Term V N K)) :
    nf zero (.xor (ts₁ ++ ts₂)) = nf zero (.xor [nf zero (.xor ts₁), nf zero (.xor ts₂)]) := by
  rw [nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
  simp [nfXorSet_append, nfXorSet_cons, nfXorSet_nil, stdFactors_nf_xor, finset_symmDiff_empty]

/-- Characterization of normalized non-standard terms: `t = .xor l` is normalized iff `l` is
sorted strictly (no duplicates), has length `≥ 2`, and consists of standard normalized nonzero
terms. -/
theorem isNormalized_xor_spec {zero : N} {l : List (Term V N K)}
    (hnorm : IsNormalized zero (.xor l)) :
    2 ≤ l.length ∧ l.Nodup ∧ (∀ u ∈ l, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u) ∧
      stdFactors zero (.xor l) = l.toFinset := by
  have hmk : mkXor zero (nfXorSet zero l) = .xor l := hnorm.nf_eq
  have hspec : ∀ u ∈ nfXorSet zero l, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u := by
    intro u hu
    rw [← stdFactors_nf_xor zero l] at hu
    exact stdFactors_nf_spec hu
  unfold mkXor at hmk
  generalize hs : (nfXorSet zero l).sort (· ≤ ·) = sl at hmk
  match sl with
  | [] => cases hmk
  | [u] =>
    have hu : u.IsStandard :=
      (hspec u (by rw [← Finset.mem_sort (r := (· ≤ ·)), hs]; exact List.mem_cons_self)).1
    have hmk' : u = .xor l := hmk
    rw [hmk'] at hu
    exact absurd hu not_false
  | a :: b :: rest =>
    have hmk' : Term.xor (a :: b :: rest) = .xor l := hmk
    injection hmk' with hl
    have hnd : (a :: b :: rest).Nodup := hs ▸ (nfXorSet zero l).sort_nodup (· ≤ ·)
    have hmem : ∀ u, u ∈ a :: b :: rest ↔ u ∈ nfXorSet zero l := fun u => by
      rw [← hs, Finset.mem_sort]
    have hall : ∀ u ∈ a :: b :: rest, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u :=
      fun u hu => hspec u ((hmem u).mp hu)
    subst hl
    refine ⟨by simp, hnd, hall, ?_⟩
    rw [← hnorm.nf_eq, stdFactors_nf_xor]
    ext u
    rw [List.mem_toFinset]
    exact (hmem u).symm

/-- Every normalized XOR term has strictly increasing factor list under `Term`'s linear order. -/
theorem isNormalized_xor_pairwise {zero : N} {l : List (Term V N K)}
    (hnorm : IsNormalized zero (.xor l)) : l.Pairwise (· < ·) := by
  have hmk : mkXor zero (nfXorSet zero l) = .xor l := hnorm.nf_eq
  have hspec : ∀ u ∈ nfXorSet zero l, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u := by
    intro u hu
    rw [← stdFactors_nf_xor zero l] at hu
    exact stdFactors_nf_spec hu
  unfold mkXor at hmk
  generalize hs : (nfXorSet zero l).sort (· ≤ ·) = sl at hmk
  match sl with
  | [] => cases hmk
  | [u] =>
    have hu : u.IsStandard :=
      (hspec u (by rw [← Finset.mem_sort (r := (· ≤ ·)), hs]; exact List.mem_cons_self)).1
    have hmk' : u = .xor l := hmk
    rw [hmk'] at hu
    exact absurd hu not_false
  | a :: b :: rest =>
    have hmk' : Term.xor (a :: b :: rest) = .xor l := hmk
    injection hmk' with hl
    have hle : (a :: b :: rest).Pairwise (· ≤ ·) := hs ▸ (nfXorSet zero l).pairwise_sort (· ≤ ·)
    have hnd : (a :: b :: rest).Nodup := hs ▸ (nfXorSet zero l).sort_nodup (· ≤ ·)
    subst hl
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
    have h2 : (a :: b :: rest)[i] ≠ (a :: b :: rest)[j] := fun heq => by
      have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      simp only [Fin.mk.injEq] at this; omega
    exact lt_of_le_of_ne h1 h2

/-- Sufficient condition for `.xor l` to be normalized: length `≥ 2`, strictly increasing under
`Term`'s linear order, and consisting of standard nonzero normalized terms. -/
theorem isNormalized_xor_of_pairwise {zero : N} {l : List (Term V N K)}
    (hlen : 2 ≤ l.length) (hpw : l.Pairwise (· < ·))
    (hall : ∀ u ∈ l, u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u) :
    IsNormalized zero (.xor l) := by
  have hnd : l.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hnfset : nfXorSet zero l = l.toFinset := nfXorSet_of_nodup_standard hnd hall
  have hsort : (nfXorSet zero l).sort (· ≤ ·) = l := by
    rw [hnfset]
    have hperm : (l.toFinset.sort (· ≤ ·)).Perm l := by
      refine (List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·)) hnd).mpr ?_
      intro u; simp [Finset.mem_sort]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (l.toFinset.pairwise_sort (· ≤ ·)) (hpw.imp (fun h => le_of_lt h))
  change mkXor zero (nfXorSet zero l) = .xor l
  unfold mkXor
  rw [hsort]
  match l, hlen with
  | a :: b :: rest, _ => rfl

/-- For a normalized term `t`, its multiset of factors coincides with `stdFactors` whenever
`t ≠ 0`. -/
theorem mem_factors_iff_mem_stdFactors {zero : N} {t u : Term V N K}
    (ht : IsNormalized zero t) (hz : t ≠ .name zero) :
    u ∈ t.factors ↔ u ∈ stdFactors zero t := by
  cases t with
  | var x | pk k | pair _ _ | senc _ _ | aenc _ _ =>
    simp [factors, stdFactors]
  | name m =>
    have hm : m ≠ zero := fun h => hz (congrArg Term.name h)
    simp [factors, stdFactors, hm]
  | xor l =>
    obtain ⟨_, _, hall, hsf⟩ := isNormalized_xor_spec ht
    rw [hsf, factors_xor_of_standard (fun w hw => (hall w hw).1)]
    simp

/-- For a normalized non-standard term `t = .xor l`, `u ∈ l ↔ u ∈ stdFactors`. -/
theorem mem_xor_iff_mem_stdFactors {zero : N} {l : List (Term V N K)}
    (ht : IsNormalized zero (.xor l)) {u : Term V N K} :
    u ∈ l ↔ u ∈ stdFactors zero (.xor l) := by
  obtain ⟨_, _, _, hsf⟩ := isNormalized_xor_spec ht
  rw [hsf, List.mem_toFinset]

/-- Equivalence between `stdFactors zero (nf zero t)` and the odd-multiplicity condition of
Table 1 (`main.tex:237`): `v` appears in `nf(t)` iff `v ≠ 0` and the number of factors of `t`
normalizing to `v` is odd. -/
theorem mem_stdFactors_nf_iff_odd_count (zero : N) (t v : Term V N K) :
    v ∈ stdFactors zero (nf zero t) ↔
      v ≠ .name zero ∧ Odd (t.factors.countP (fun u => decide (nf zero u = v))) := by
  suffices h : ∀ n (r : Term V N K), r.treeSize ≤ n →
      (v ∈ stdFactors zero (nf zero r) ↔
        v ≠ .name zero ∧ Odd (r.factors.countP (fun u => decide (nf zero u = v)))) from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro r hr; exact absurd (treeSize_pos r) (by omega)
  | succ n ih =>
    intro r hr
    have hcnt : ∀ (p : Term V N K → Bool) (a : Term V N K),
        Multiset.countP (fun u => p u = true) {a} = if p a then 1 else 0 := fun p a => by
      change Multiset.countP (fun u => p u = true) (a ::ₘ 0) = _
      rw [Multiset.countP_cons, Multiset.countP_zero]
      simp
    have hstd_case : ∀ (u : Term V N K), u.IsStandard → (nf zero u).IsStandard →
        nf zero u ≠ .name zero →
        (v ∈ stdFactors zero (nf zero u) ↔
          v ≠ .name zero ∧ Odd (u.factors.countP (fun w => decide (nf zero w = v)))) := by
      intro u hu hnfstd hnz
      rw [factors_of_isStandard hu, hcnt, stdFactors_of_standard_ne_zero hnfstd hnz,
        Finset.mem_singleton]
      by_cases hveq : nf zero u = v
      · subst hveq; simp [hnz]
      · simp [hveq, Ne.symm hveq]
    cases r with
    | xor ts =>
      rw [stdFactors_nf_xor]
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          (v ∈ nfXorSet zero l ↔
            v ≠ .name zero ∧
              Odd ((factorsList l).countP (fun u => decide (nf zero u = v)))) := by
        intro l hl
        induction l with
        | nil => simp [nfXorSet, factorsList]
        | cons w ws ihw =>
          simp only [nfXorSet, factorsList, Multiset.countP_add, Finset.mem_symmDiff]
          rw [ih w (hl w List.mem_cons_self),
            ihw (fun a ha => hl a (List.mem_cons_of_mem w ha))]
          by_cases hv : v = .name zero
          · simp [hv]
          · simp only [hv, ne_eq, not_false_eq_true, true_and]
            rw [Nat.odd_add, ← Nat.not_odd_iff_even]
            tauto
      exact hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega)
    | var x => exact hstd_case (.var x) trivial (by simp) (by simp)
    | pk k => exact hstd_case (.pk k) trivial (by simp) (by simp)
    | pair a b => exact hstd_case (.pair a b) trivial (by simp) (by simp)
    | senc a b => exact hstd_case (.senc a b) trivial (by simp) (by simp)
    | aenc a k => exact hstd_case (.aenc a k) trivial (by simp) (by simp)
    | name m =>
      simp only [factors, nf_name]
      rw [hcnt]
      by_cases hm : m = zero
      · subst hm
        simp only [stdFactors, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
        intro hne
        have hne' : ¬ (Term.name (V := V) (K := K) m = v) := Ne.symm hne
        simp [nf_name, hne']
      · exact hstd_case (.name m) trivial (by simp)
          (fun h => by rw [nf_name] at h; exact hm (Term.name.inj h))

/-- `nf zero t = .name zero` iff `stdFactors zero (nf zero t) = ∅`. -/
theorem nf_eq_zero_iff (zero : N) (t : Term V N K) :
    nf zero t = .name zero ↔ stdFactors zero (nf zero t) = ∅ := by
  have h := nf_eq_iff_stdFactors_eq (zero := zero) (t₁ := t) (t₂ := .name zero)
  simpa [nf_name, stdFactors_name_zero] using h

/-- For a standard normalized term `t ≠ 0`, `nf zero u = t` iff
`stdFactors zero (nf zero u) = {t}`. -/
theorem nf_eq_standard_iff {zero : N} {u t : Term V N K}
    (hs : t.IsStandard) (hn : IsNormalized zero t) (hz : t ≠ .name zero) :
    nf zero u = t ↔ stdFactors zero (nf zero u) = {t} := by
  have h := nf_eq_iff_stdFactors_eq (zero := zero) (t₁ := u) (t₂ := t)
  rw [hn.nf_eq, stdFactors_of_standard_ne_zero hs hz] at h
  exact h

/-- Cancellation law for XOR normal forms: `nf(a ⊕ b) = c` iff `nf(a ⊕ c) = b` for normalized
`b, c`. -/
theorem nf_xor_two_eq_iff {zero : N} {a b c : Term V N K}
    (hb : IsNormalized zero b) (hc : IsNormalized zero c) :
    nf zero (.xor [a, b]) = c ↔ nf zero (.xor [a, c]) = b := by
  rw [← hc.nf_eq, nf_eq_iff_stdFactors_eq, stdFactors_nf_xor,
    ← hb.nf_eq, nf_eq_iff_stdFactors_eq, stdFactors_nf_xor]
  simp only [nfXorSet_cons, nfXorSet_nil, finset_symmDiff_empty, hb.nf_eq, hc.nf_eq]
  constructor <;> intro h
  · rw [← h, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
  · rw [← h, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]

/-! ### Lemma `lem:funcnormA` (`main.tex:531–533`) -/

/-- Canonical XOR constructor matching `main.tex:213`: `⊕ ∅ := 0`, `⊕ {t} := t`, and
`⊕ M := .xor M` for lists of length `≥ 2`. -/
def mkMultisetXor (zero : N) : List (Term V N K) → Term V N K
  | [] => .name zero
  | [u] => u
  | l => .xor l

omit [LinearOrder V] [LinearOrder N] [LinearOrder K] in
@[simp] theorem mkMultisetXor_nil (zero : N) :
    mkMultisetXor zero ([] : List (Term V N K)) = .name zero := by simp [mkMultisetXor]

omit [LinearOrder V] [LinearOrder N] [LinearOrder K] in
@[simp] theorem mkMultisetXor_singleton (zero : N) (u : Term V N K) :
    mkMultisetXor zero [u] = u := by simp [mkMultisetXor]

omit [LinearOrder V] [LinearOrder N] [LinearOrder K] in
@[simp] theorem mkMultisetXor_cons_cons (zero : N) (a b : Term V N K) (rest : List (Term V N K)) :
    mkMultisetXor zero (a :: b :: rest) = .xor (a :: b :: rest) := by simp [mkMultisetXor]

theorem mkXor_eq_mkMultisetXor (zero : N) (s : Finset (Term V N K)) :
    mkXor zero s = mkMultisetXor zero (s.sort (· ≤ ·)) := by
  unfold mkXor
  cases s.sort (· ≤ ·) with
  | nil => rfl
  | cons a l => cases l <;> rfl

/-- Symmetric-difference fold of a `Finset`-valued function `g` over a finite set `s`. -/
def symmDiffBiFold {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β) :
    Finset β :=
  s.fold symmDiff ∅ g

theorem symmDiffBiFold_empty {α β : Type*} [DecidableEq β] (g : α → Finset β) :
    symmDiffBiFold (∅ : Finset α) g = ∅ :=
  Finset.fold_empty

theorem symmDiffBiFold_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    {a : α} {s : Finset α} (ha : a ∉ s) (g : α → Finset β) :
    symmDiffBiFold (insert a s) g = symmDiff (g a) (symmDiffBiFold s g) :=
  Finset.fold_insert ha

theorem symmDiffBiFold_symmDiff_singleton {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (s : Finset α) (g : α → Finset β) :
    symmDiffBiFold (symmDiff {a} s) g = symmDiff (g a) (symmDiffBiFold s g) := by
  by_cases ha : a ∈ s
  · have h1 : symmDiff ({a} : Finset α) s = s.erase a := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨hxs, hxa⟩)
        · exact absurd ha h
        · exact ⟨hxa, hxs⟩
      · rintro ⟨hxa, hxs⟩
        exact Or.inr ⟨hxs, hxa⟩
    have h2 : insert a (s.erase a) = s := Finset.insert_erase ha
    rw [h1, ← h2, symmDiffBiFold_insert (Finset.notMem_erase a s), h2]
    rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
  · have h1 : symmDiff ({a} : Finset α) s = insert a s := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨hxs, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hxs
      · rintro (rfl | hxs)
        · exact Or.inl ⟨rfl, ha⟩
        · exact Or.inr ⟨hxs, fun h => ha (h ▸ hxs)⟩
    rw [h1, symmDiffBiFold_insert ha]

theorem symmDiffBiFold_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s₁ s₂ : Finset α) (g : α → Finset β) :
    symmDiffBiFold (symmDiff s₁ s₂) g =
      symmDiff (symmDiffBiFold s₁ g) (symmDiffBiFold s₂ g) := by
  induction s₁ using Finset.induction_on with
  | empty => simp [finset_empty_symmDiff, symmDiffBiFold_empty]
  | insert x s hx ihs =>
    have h1 : insert x s = symmDiff {x} s := by
      ext y; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | hy)
        · exact Or.inl ⟨rfl, hx⟩
        · exact Or.inr ⟨hy, fun h => hx (h ▸ hy)⟩
      · rintro (⟨rfl, _⟩ | ⟨hy, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hy
    rw [h1, symmDiff_assoc, symmDiffBiFold_symmDiff_singleton,
      symmDiffBiFold_symmDiff_singleton, ihs, symmDiff_assoc]

theorem nfXorSet_map_eq_symmDiffBiFold_of_nodup {zero : N}
    (f : Term V N K → Term V N K) {l : List (Term V N K)} (hnd : l.Nodup) :
    nfXorSet zero (l.map f) =
      symmDiffBiFold l.toFinset (fun u => stdFactors zero (nf zero (f u))) := by
  induction l with
  | nil => simp [symmDiffBiFold_empty]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, nfXorSet_cons, List.toFinset_cons]
    rw [symmDiffBiFold_insert (by simpa using hnd.1), ih hnd.2]

private theorem nfXorSet_map_eq_symmDiffBiFold {zero : N} {f : Term V N K → Term V N K}
    (hf0 : f (.name zero) = .name zero) {l : List (Term V N K)}
    (hl : ∀ u ∈ l, u.IsStandard ∧ IsNormalized zero u) :
    nfXorSet zero (l.map f) =
      symmDiffBiFold (nfXorSet zero l) (fun u => stdFactors zero (nf zero (f u))) := by
  induction l with
  | nil => simp [symmDiffBiFold_empty]
  | cons a as ih =>
    have ha := hl a List.mem_cons_self
    have has := ih (fun u hu => hl u (List.mem_cons_of_mem a hu))
    simp only [List.map_cons, nfXorSet_cons, ha.2.nf_eq]
    by_cases haz : a = .name zero
    · subst haz
      simp [hf0, finset_empty_symmDiff, has]
    · rw [stdFactors_of_standard_ne_zero ha.1 haz, symmDiffBiFold_symmDiff_singleton, has]

/-- **Lemma `lem:funcnormA`** (`main.tex:531–533`): if `f` distributes over `⊕` on lists of
standard normalized terms (identifying `⊕ ∅ := 0` and `⊕ {t} := t` as in `main.tex:213`), then
`f(nf(⊕ A)) = nf(⊕ f(A))` for every list `A` of standard normalized terms. -/
theorem func_nf_xor {zero : N} {f : Term V N K → Term V N K}
    (hf : ∀ M : List (Term V N K), (∀ u ∈ M, u.IsStandard ∧ IsNormalized zero u) →
      f (mkMultisetXor zero M) = nf zero (.xor (M.map f)))
    (A : List (Term V N K)) (hA : ∀ u ∈ A, u.IsStandard ∧ IsNormalized zero u) :
    f (nf zero (.xor A)) = nf zero (.xor (A.map f)) := by
  have hf0 : f (.name zero) = .name zero := by
    simpa [mkMultisetXor] using hf [] (fun _ h => by cases h)
  change f (mkXor zero (nfXorSet zero A)) = nf zero (.xor (A.map f))
  rw [mkXor_eq_mkMultisetXor]
  let B := (nfXorSet zero A).sort (· ≤ ·)
  have hBmem : ∀ u, u ∈ B ↔ u ∈ nfXorSet zero A := fun u => Finset.mem_sort (· ≤ ·)
  have hBspec : ∀ u ∈ B, u.IsStandard ∧ IsNormalized zero u := by
    intro u hu
    have hsf : u ∈ stdFactors zero (nf zero (.xor A)) := by
      rw [stdFactors_nf_xor]; exact (hBmem u).mp hu
    exact ⟨(stdFactors_nf_spec hsf).1, (stdFactors_nf_spec hsf).2.2⟩
  rw [hf B hBspec, nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
  rw [nfXorSet_map_eq_symmDiffBiFold_of_nodup f (Finset.sort_nodup _ _),
    nfXorSet_map_eq_symmDiffBiFold hf0 hA]
  have hBset : B.toFinset = nfXorSet zero A := by
    ext u
    rw [List.mem_toFinset]
    exact hBmem u
  rw [hBset]

end Normalize

end Term

end Papers.arxiv_2506_24072
