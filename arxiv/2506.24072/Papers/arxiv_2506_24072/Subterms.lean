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

public import Papers.arxiv_2506_24072.Terms
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

/-!
# Subterms, DAG Size, Variables, and Substitutions

This module formalizes the subterm closure `st(t)`, DAG size `‖t‖ = |st(t)|`, variable sets
`vars(t)`, ground terms `G`, finite-domain substitutions `σ`, and Corollary `cor:normintsub` (1)
from Section 1 (`main.tex:223–250`, Table 1) and Section 3.1 (`main.tex:551–568`) of R Ramanujam,
Vaishnavi Sundararajan, and S P Suresh, *Protocol insecurity with finitely many sessions and XOR*
(`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.Term.subterms`, `Papers.arxiv_2506_24072.Term.subtermsSet`:
  subterm closure `st(t)` and `st(X)`.
* `Papers.arxiv_2506_24072.Term.dagSize`, `Papers.arxiv_2506_24072.Term.setDagSize`:
  DAG size `‖t‖` and `‖X‖`.
* `Papers.arxiv_2506_24072.Term.vars`, `Papers.arxiv_2506_24072.Term.IsGround`:
  variable set and groundness.
* `Papers.arxiv_2506_24072.Subst`: finite-domain substitution with `Subst.apply` and
  `Subst.dagSize`.

## Main results

* `Papers.arxiv_2506_24072.Term.subterms_xor_eq`: exact Table 1 equation for `st(⊕ M)`.
* `Papers.arxiv_2506_24072.Term.subterms_subset_of_mem_subterms`: transitivity of `st`.
* `Papers.arxiv_2506_24072.Term.isNormalized_of_mem_subterms`: subterms of normalized terms are
  normalized.
* `Papers.arxiv_2506_24072.Subst.nf_apply_nf_xor`: Corollary `cor:normintsub` (1)
  (`main.tex:551–557`).
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

namespace Term

variable {V : Type u} {N : Type v} {K : Type w}

/-! ### Homomorphic variable application (`main.tex:246–248`) -/

mutual
  /-- Applying a variable map `f : V → Term V N K` homomorphically to a term
  (`main.tex:246–248`). -/
  def mapVar (f : V → Term V N K) : Term V N K → Term V N K
    | .var x => f x
    | .name m => .name m
    | .pk k => .pk k
    | .pair u v => .pair (mapVar f u) (mapVar f v)
    | .senc u v => .senc (mapVar f u) (mapVar f v)
    | .aenc u k => .aenc (mapVar f u) k
    | .xor ts => .xor (mapVarList f ts)

  /-- Applying `mapVar f` elementwise to a list of terms. -/
  def mapVarList (f : V → Term V N K) : List (Term V N K) → List (Term V N K)
    | [] => []
    | t :: ts => mapVar f t :: mapVarList f ts
end

@[simp] theorem mapVar_var (f : V → Term V N K) (x : V) : mapVar f (.var x) = f x := by
  simp [mapVar]
@[simp] theorem mapVar_name (f : V → Term V N K) (m : N) : mapVar f (.name m) = .name m := by
  simp [mapVar]
@[simp] theorem mapVar_pk (f : V → Term V N K) (k : K) : mapVar f (.pk k) = .pk k := by
  simp [mapVar]
@[simp] theorem mapVar_pair (f : V → Term V N K) (u v : Term V N K) :
    mapVar f (.pair u v) = .pair (mapVar f u) (mapVar f v) := by simp [mapVar]
@[simp] theorem mapVar_senc (f : V → Term V N K) (u v : Term V N K) :
    mapVar f (.senc u v) = .senc (mapVar f u) (mapVar f v) := by simp [mapVar]
@[simp] theorem mapVar_aenc (f : V → Term V N K) (u : Term V N K) (k : K) :
    mapVar f (.aenc u k) = .aenc (mapVar f u) k := by simp [mapVar]

theorem mapVar_xor (f : V → Term V N K) (ts : List (Term V N K)) :
    mapVar f (.xor ts) = .xor (ts.map (mapVar f)) := by
  suffices h : mapVarList f ts = ts.map (mapVar f) by simp [mapVar, h]
  induction ts with
  | nil => simp [mapVarList]
  | cons t ts ih => simp [mapVarList, ih]

theorem mapVar_id (t : Term V N K) : mapVar Term.var t = t := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n → mapVar Term.var t = t from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var _ | name _ | pk _ => simp [mapVar]
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp [ih a (by omega), ih b (by omega)]
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp [ih a (by omega), ih b (by omega)]
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp [ih a (by omega)]
    | xor ts =>
      rw [mapVar_xor]
      congr 1
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          l.map (mapVar Term.var) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons w ws ihw =>
          simp only [List.map_cons, ih w (hl w List.mem_cons_self),
            ihw (fun a ha => hl a (List.mem_cons_of_mem w ha))]
      exact hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega)

/-! ### Variables and ground terms (`main.tex:245`) -/

section Vars
variable [DecidableEq V]

mutual
  /-- The finite set of variables `vars(t)` appearing in a term `t` (`main.tex:245`). -/
  def vars : Term V N K → Finset V
    | .var x => {x}
    | .name _ | .pk _ => ∅
    | .pair u v | .senc u v => vars u ∪ vars v
    | .aenc u _ => vars u
    | .xor ts => varsList ts

  /-- Variables occurring in a list of terms. -/
  def varsList : List (Term V N K) → Finset V
    | [] => ∅
    | t :: ts => vars t ∪ varsList ts
end

/-- Variables appearing in a finite set of terms. -/
def varsSet (X : Finset (Term V N K)) : Finset V :=
  X.biUnion vars

theorem mem_varsSet {X : Finset (Term V N K)} {x : V} :
    x ∈ varsSet X ↔ ∃ t ∈ X, x ∈ t.vars := by
  simp [varsSet]

theorem varsSet_union [DecidableEq (Term V N K)] (X Y : Finset (Term V N K)) :
    varsSet (X ∪ Y) = varsSet X ∪ varsSet Y := by
  simp [varsSet, Finset.union_biUnion]

theorem varsSet_insert [DecidableEq (Term V N K)] (t : Term V N K) (X : Finset (Term V N K)) :
    varsSet (insert t X) = t.vars ∪ varsSet X := by
  simp [varsSet]

theorem varsSet_mono {X Y : Finset (Term V N K)} (h : X ⊆ Y) :
    varsSet X ⊆ varsSet Y :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A term is *ground* if it contains no variables (`main.tex:245`). -/
@[expose] def IsGround (t : Term V N K) : Prop :=
  t.vars = ∅

instance instDecidableIsGround (t : Term V N K) : Decidable t.IsGround :=
  inferInstanceAs (Decidable (t.vars = ∅))

theorem isGround_iff_vars_eq_empty {t : Term V N K} : t.IsGround ↔ t.vars = ∅ := Iff.rfl

@[simp] theorem not_isGround_var (x : V) : ¬ (Term.var (N := N) (K := K) x).IsGround := by
  simp [IsGround, vars]

@[simp] theorem isGround_name (m : N) : (Term.name (V := V) (K := K) m).IsGround := by
  simp [IsGround, vars]

@[simp] theorem isGround_pk (k : K) : (Term.pk (V := V) (N := N) k).IsGround := by
  simp [IsGround, vars]

@[simp] theorem vars_var (x : V) : (Term.var (N := N) (K := K) x).vars = {x} := by simp [vars]
@[simp] theorem vars_name (m : N) : (Term.name (V := V) (K := K) m).vars = ∅ := by simp [vars]
@[simp] theorem vars_pk (k : K) : (Term.pk (V := V) (N := N) k).vars = ∅ := by simp [vars]
@[simp] theorem vars_pair (u v : Term V N K) : (Term.pair u v).vars = u.vars ∪ v.vars := by
  simp [vars]
@[simp] theorem vars_senc (u v : Term V N K) : (Term.senc u v).vars = u.vars ∪ v.vars := by
  simp [vars]
@[simp] theorem vars_aenc (u : Term V N K) (k : K) : (Term.aenc u k).vars = u.vars := by
  simp [vars]

theorem vars_xor_cons (t : Term V N K) (ts : List (Term V N K)) :
    (Term.xor (t :: ts)).vars = t.vars ∪ (Term.xor ts).vars := by
  simp [vars, varsList]

theorem vars_xor_nil : (Term.xor ([] : List (Term V N K))).vars = ∅ := by
  simp [vars, varsList]

theorem vars_subset_of_mem_factors {t u : Term V N K} (hu : u ∈ t.factors) :
    u.vars ⊆ t.vars := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n → ∀ u ∈ t.factors, u.vars ⊆ t.vars from
    h t.treeSize t le_rfl u hu
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht u hu
    cases t with
    | xor ts =>
      rw [factors_xor] at hu
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          u ∈ factorsList l → u.vars ⊆ varsList l := by
        intro l hl hm
        induction l with
        | nil => simp at hm
        | cons w ws ihw =>
          simp only [factorsList_cons, Multiset.mem_add] at hm
          simp only [varsList]
          rcases hm with hw | hws
          · exact (ih w (hl w List.mem_cons_self) u hw).trans Finset.subset_union_left
          · exact (ihw (fun a ha => hl a (List.mem_cons_of_mem w ha)) hws).trans
              Finset.subset_union_right
      simpa [vars] using hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega) hu
    | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      simp only [factors_var, factors_name, factors_pk, factors_pair, factors_senc, factors_aenc,
        Multiset.mem_singleton] at hu
      subst hu; exact Finset.Subset.refl _

theorem mapVar_congr {f g : V → Term V N K} {t : Term V N K}
    (hfg : ∀ x ∈ t.vars, f x = g x) : mapVar f t = mapVar g t := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      (∀ x ∈ t.vars, f x = g x) → mapVar f t = mapVar g t from
    h t.treeSize t le_rfl hfg
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht hfg
    cases t with
    | var x => exact hfg x (Finset.mem_singleton_self x)
    | name _ | pk _ => simp [mapVar]
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp only [mapVar_pair]
      rw [ih a (by omega) (fun x hx => hfg x (Finset.mem_union_left _ hx)),
        ih b (by omega) (fun x hx => hfg x (Finset.mem_union_right _ hx))]
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp only [mapVar_senc]
      rw [ih a (by omega) (fun x hx => hfg x (Finset.mem_union_left _ hx)),
        ih b (by omega) (fun x hx => hfg x (Finset.mem_union_right _ hx))]
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp only [mapVar_aenc]
      rw [ih a (by omega) hfg]
    | xor ts =>
      rw [mapVar_xor, mapVar_xor]
      congr 1
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          (∀ x ∈ varsList l, f x = g x) → l.map (mapVar f) = l.map (mapVar g) := by
        intro l hl hfg'
        induction l with
        | nil => rfl
        | cons w ws ihw =>
          simp only [List.map_cons]
          rw [ih w (hl w List.mem_cons_self) (fun x hx => hfg' x (Finset.mem_union_left _ hx)),
            ihw (fun a ha => hl a (List.mem_cons_of_mem w ha))
              (fun x hx => hfg' x (Finset.mem_union_right _ hx))]
      exact hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega) hfg

theorem mapVar_eq_self_of_isGround (f : V → Term V N K) {t : Term V N K} (ht : t.IsGround) :
    mapVar f t = t := by
  have h : mapVar f t = mapVar Term.var t :=
    mapVar_congr (fun x hx => by simp [IsGround] at ht; simp [ht] at hx)
  exact h.trans (mapVar_id t)

theorem vars_mapVar (f : V → Term V N K) (t : Term V N K) :
    (mapVar f t).vars = t.vars.biUnion (fun x => (f x).vars) := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      (mapVar f t).vars = t.vars.biUnion (fun x => (f x).vars) from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var x => simp
    | name _ | pk _ => simp
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp [ih a (by omega), ih b (by omega), Finset.union_biUnion]
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp [ih a (by omega), ih b (by omega), Finset.union_biUnion]
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp [ih a (by omega)]
    | xor ts =>
      rw [mapVar_xor]
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          varsList (l.map (mapVar f)) = (varsList l).biUnion (fun x => (f x).vars) := by
        intro l hl
        induction l with
        | nil => simp [varsList]
        | cons w ws ihw =>
          simp only [List.map_cons, varsList, Finset.union_biUnion]
          rw [ih w (hl w List.mem_cons_self),
            ihw (fun a ha => hl a (List.mem_cons_of_mem w ha))]
      simpa [vars] using hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega)

end Vars

/-! ### Subterms and DAG size (Table 1, `main.tex:223–243`) -/

section Ordered
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

mutual
  /-- The finite set of subterms `st(t)` of a term `t` (`main.tex:230–243`, Table 1). -/
  def subterms (keyToName : K ↪ N) : Term V N K → Finset (Term V N K)
    | .var x => {.var x}
    | .name m => {.name m}
    | .pk k => {.pk k, .name (keyToName k)}
    | .pair u v => insert (.pair u v) (subterms keyToName u ∪ subterms keyToName v)
    | .senc u v => insert (.senc u v) (subterms keyToName u ∪ subterms keyToName v)
    | .aenc u k =>
        insert (.aenc u k)
          (insert (.pk k) (insert (.name (keyToName k)) (subterms keyToName u)))
    | .xor ts => insert (.xor ts) (factorSubtermsList keyToName ts)

  /-- Union of `subterms` over all standard factors of a term. -/
  def factorSubterms (keyToName : K ↪ N) : Term V N K → Finset (Term V N K)
    | .xor ts => factorSubtermsList keyToName ts
    | t => subterms keyToName t

  /-- Union of `factorSubterms` over a list of terms. -/
  def factorSubtermsList (keyToName : K ↪ N) : List (Term V N K) → Finset (Term V N K)
    | [] => ∅
    | t :: ts => factorSubterms keyToName t ∪ factorSubtermsList keyToName ts
end

/-- Subterms of a finite set of terms `st(X) = ⋃_{t ∈ X} st(t)` (`main.tex:223`). -/
def subtermsSet (keyToName : K ↪ N) (X : Finset (Term V N K)) : Finset (Term V N K) :=
  X.biUnion (subterms keyToName)

/-- DAG size `‖t‖ = |st(t)|` of a term (`main.tex:223`). -/
def dagSize (keyToName : K ↪ N) (t : Term V N K) : ℕ :=
  (subterms keyToName t).card

/-- DAG size `‖X‖ = |st(X)|` of a finite set of terms (`main.tex:223`). -/
def setDagSize (keyToName : K ↪ N) (X : Finset (Term V N K)) : ℕ :=
  (subtermsSet keyToName X).card

@[simp] theorem subterms_var (keyToName : K ↪ N) (x : V) :
    subterms keyToName (Term.var (N := N) (K := K) x) = {.var x} := by simp [subterms]
@[simp] theorem subterms_name (keyToName : K ↪ N) (m : N) :
    subterms keyToName (Term.name (V := V) (K := K) m) = {.name m} := by simp [subterms]
@[simp] theorem subterms_pk (keyToName : K ↪ N) (k : K) :
    subterms keyToName (Term.pk (V := V) (N := N) k) = {.pk k, .name (keyToName k)} := by
  simp [subterms]
@[simp] theorem subterms_pair (keyToName : K ↪ N) (u v : Term V N K) :
    subterms keyToName (.pair u v) =
      insert (.pair u v) (subterms keyToName u ∪ subterms keyToName v) := by simp [subterms]
@[simp] theorem subterms_senc (keyToName : K ↪ N) (u v : Term V N K) :
    subterms keyToName (.senc u v) =
      insert (.senc u v) (subterms keyToName u ∪ subterms keyToName v) := by simp [subterms]
@[simp] theorem subterms_aenc (keyToName : K ↪ N) (u : Term V N K) (k : K) :
    subterms keyToName (.aenc u k) =
      insert (.aenc u k)
        (insert (.pk k) (insert (.name (keyToName k)) (subterms keyToName u))) := by
  simp [subterms]

theorem self_mem_subterms (keyToName : K ↪ N) (t : Term V N K) :
    t ∈ subterms keyToName t := by
  cases t <;> simp [subterms]

private theorem factorSubterms_eq_biUnion (keyToName : K ↪ N) :
    ∀ n (t : Term V N K), t.treeSize ≤ n →
      factorSubterms keyToName t = t.factors.toFinset.biUnion (subterms keyToName)
  | 0, t, h => absurd (treeSize_pos t) (by omega)
  | n + 1, .var x, _ => by simp [factorSubterms]
  | n + 1, .name m, _ => by simp [factorSubterms]
  | n + 1, .pk k, _ => by simp [factorSubterms]
  | n + 1, .pair u v, _ => by simp [factorSubterms]
  | n + 1, .senc u v, _ => by simp [factorSubterms]
  | n + 1, .aenc u k, _ => by simp [factorSubterms]
  | n + 1, .xor ts, h => by
    have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
        factorSubtermsList keyToName l =
          (factorsList l).toFinset.biUnion (subterms keyToName) := by
      intro l hl
      induction l with
      | nil => simp [factorSubtermsList]
      | cons w ws ih =>
        simp only [factorSubtermsList, factorsList_cons, Multiset.toFinset_add,
          Finset.union_biUnion]
        rw [factorSubterms_eq_biUnion keyToName n w (hl w List.mem_cons_self),
          ih (fun a ha => hl a (List.mem_cons_of_mem w ha))]
    simpa [factorSubterms, factors_xor] using
      hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega)

/-- Exact Table 1 equation for `subterms` of an XOR term (`main.tex:237`):
`st(⊕ M) = {⊕ M} ∪ ⋃_{u ∈ fac(⊕ M)} st(u)`. -/
theorem subterms_xor_eq (keyToName : K ↪ N) (ts : List (Term V N K)) :
    subterms keyToName (.xor ts) =
      insert (.xor ts) ((Term.xor ts).factors.toFinset.biUnion (subterms keyToName)) := by
  have h := factorSubterms_eq_biUnion keyToName (Term.xor ts).treeSize (.xor ts) le_rfl
  simpa [subterms, factorSubterms] using congrArg (insert (Term.xor ts)) h

theorem subterms_subset_of_mem_subterms {keyToName : K ↪ N} {t u : Term V N K}
    (hu : u ∈ subterms keyToName t) : subterms keyToName u ⊆ subterms keyToName t := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      ∀ u ∈ subterms keyToName t, subterms keyToName u ⊆ subterms keyToName t from
    h t.treeSize t le_rfl u hu
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht u hu
    cases t with
    | var x =>
      simp only [subterms_var, Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.refl _
    | name m =>
      simp only [subterms_name, Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.refl _
    | pk k =>
      simp only [subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.Subset.refl _
      · intro w hw; simp only [subterms_name, Finset.mem_singleton] at hw; subst hw; simp
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp only [subterms_pair, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | ha | hb
      · exact Finset.Subset.refl _
      · rw [subterms_pair]
        exact (ih a (by omega) u ha).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · rw [subterms_pair]
        exact (ih b (by omega) u hb).trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp only [subterms_senc, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | ha | hb
      · exact Finset.Subset.refl _
      · rw [subterms_senc]
        exact (ih a (by omega) u ha).trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · rw [subterms_senc]
        exact (ih b (by omega) u hb).trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp only [subterms_aenc, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | rfl | ha
      · exact Finset.Subset.refl _
      · intro w hw
        simp only [subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp
      · intro w hw
        simp only [subterms_name, Finset.mem_singleton] at hw; subst hw; simp
      · exact (ih a (by omega) u ha).trans (fun w hw => by simp [subterms_aenc, hw])
    | xor ts =>
      rw [subterms_xor_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset] at hu
      rcases hu with rfl | ⟨w, hw, huw⟩
      · exact Finset.Subset.refl _
      · rw [subterms_xor_eq]
        have hlt := treeSize_lt_xor_of_mem_factors hw
        exact (ih w (by omega) u huw).trans
          ((Finset.subset_biUnion_of_mem (subterms keyToName) (Multiset.mem_toFinset.mpr hw)).trans
            (Finset.subset_insert _ _))

theorem mem_subterms_trans {keyToName : K ↪ N} {t u v : Term V N K}
    (hu : u ∈ subterms keyToName t) (hv : v ∈ subterms keyToName u) :
    v ∈ subterms keyToName t :=
  subterms_subset_of_mem_subterms hu hv

theorem subset_subtermsSet (keyToName : K ↪ N) (X : Finset (Term V N K)) :
    X ⊆ subtermsSet keyToName X :=
  fun t ht => Finset.mem_biUnion.mpr ⟨t, ht, self_mem_subterms keyToName t⟩

theorem subtermsSet_mono {keyToName : K ↪ N} {X Y : Finset (Term V N K)} (h : X ⊆ Y) :
    subtermsSet keyToName X ⊆ subtermsSet keyToName Y :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem subtermsSet_subtermsSet (keyToName : K ↪ N) (X : Finset (Term V N K)) :
    subtermsSet keyToName (subtermsSet keyToName X) = subtermsSet keyToName X := by
  apply Finset.Subset.antisymm
  · intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
    rcases Finset.mem_biUnion.mp hv with ⟨t, ht, hvt⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, mem_subterms_trans hvt huv⟩
  · exact subset_subtermsSet keyToName _

theorem subtermsSet_union (keyToName : K ↪ N) (X Y : Finset (Term V N K)) :
    subtermsSet keyToName (X ∪ Y) = subtermsSet keyToName X ∪ subtermsSet keyToName Y :=
  Finset.union_biUnion

theorem subtermsSet_insert (keyToName : K ↪ N) (t : Term V N K) (X : Finset (Term V N K)) :
    subtermsSet keyToName (insert t X) = subterms keyToName t ∪ subtermsSet keyToName X :=
  Finset.biUnion_insert

theorem mem_subtermsSet {keyToName : K ↪ N} {X : Finset (Term V N K)} {u : Term V N K} :
    u ∈ subtermsSet keyToName X ↔ ∃ t ∈ X, u ∈ subterms keyToName t := by
  simp [subtermsSet]

theorem mem_subtermsSet_trans {keyToName : K ↪ N} {X : Finset (Term V N K)} {u v : Term V N K}
    (hu : u ∈ subtermsSet keyToName X) (hv : v ∈ subterms keyToName u) :
    v ∈ subtermsSet keyToName X := by
  rcases mem_subtermsSet.mp hu with ⟨t, ht, hut⟩
  exact mem_subtermsSet.mpr ⟨t, ht, mem_subterms_trans hut hv⟩

theorem subtermsSet_empty (keyToName : K ↪ N) :
    subtermsSet keyToName (∅ : Finset (Term V N K)) = ∅ := by
  simp [subtermsSet]

theorem factor_mem_subterms {keyToName : K ↪ N} {t u : Term V N K} (hu : u ∈ t.factors) :
    u ∈ subterms keyToName t := by
  cases t with
  | xor ts =>
    rw [subterms_xor_eq]
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨u, Multiset.mem_toFinset.mpr hu, self_mem_subterms keyToName u⟩)
  | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
    simp only [factors_var, factors_name, factors_pk, factors_pair, factors_senc, factors_aenc,
      Multiset.mem_singleton] at hu
    subst hu
    exact self_mem_subterms keyToName _

theorem isNormalized_of_mem_subterms {zero : N} {keyToName : K ↪ N} {t u : Term V N K}
    (ht : IsNormalized zero t) (hu : u ∈ subterms keyToName t) : IsNormalized zero u := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n → IsNormalized zero t →
      ∀ u ∈ subterms keyToName t, IsNormalized zero u from
    h t.treeSize t le_rfl ht u hu
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht hnorm u hu
    cases t with
    | var x =>
      simp only [subterms_var, Finset.mem_singleton] at hu
      subst hu; exact isNormalized_var zero x
    | name m =>
      simp only [subterms_name, Finset.mem_singleton] at hu
      subst hu; exact isNormalized_name zero m
    | pk k =>
      simp only [subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact isNormalized_pk zero k
      · exact isNormalized_name zero _
    | pair a b =>
      simp only [treeSize_pair] at ht
      have hpa : IsNormalized zero a ∧ IsNormalized zero b := by
        simpa [IsNormalized, nf_pair] using hnorm
      simp only [subterms_pair, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | ha | hb
      · exact hnorm
      · exact ih a (by omega) hpa.1 u ha
      · exact ih b (by omega) hpa.2 u hb
    | senc a b =>
      simp only [treeSize_senc] at ht
      have hsa : IsNormalized zero a ∧ IsNormalized zero b := by
        simpa [IsNormalized, nf_senc] using hnorm
      simp only [subterms_senc, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | ha | hb
      · exact hnorm
      · exact ih a (by omega) hsa.1 u ha
      · exact ih b (by omega) hsa.2 u hb
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      have haa : IsNormalized zero a := by simpa [IsNormalized, nf_aenc] using hnorm
      simp only [subterms_aenc, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | rfl | ha
      · exact hnorm
      · exact isNormalized_pk zero k
      · exact isNormalized_name zero _
      · exact ih a (by omega) haa u ha
    | xor ts =>
      obtain ⟨_, _, hall, _⟩ := isNormalized_xor_spec hnorm
      rw [subterms_xor_eq, factors_xor_of_standard (fun w hw => (hall w hw).1)] at hu
      simp only [Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset,
        Multiset.mem_coe] at hu
      rcases hu with rfl | ⟨w, hw, huw⟩
      · exact hnorm
      · have hwlt := treeSize_lt_xor hw
        exact ih w (by omega) (hall w hw).2.2 u huw

theorem vars_subset_of_mem_subterms {keyToName : K ↪ N} {t u : Term V N K}
    (hu : u ∈ subterms keyToName t) : u.vars ⊆ t.vars := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      ∀ u ∈ subterms keyToName t, u.vars ⊆ t.vars from
    h t.treeSize t le_rfl u hu
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht u hu
    cases t with
    | var _ | name _ =>
      simp only [subterms, Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.refl _
    | pk k =>
      simp only [subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp only [subterms_pair, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | ha | hb
      · exact Finset.Subset.refl _
      · exact (ih a (by omega) u ha).trans Finset.subset_union_left
      · exact (ih b (by omega) u hb).trans Finset.subset_union_right
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp only [subterms_senc, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | ha | hb
      · exact Finset.Subset.refl _
      · exact (ih a (by omega) u ha).trans Finset.subset_union_left
      · exact (ih b (by omega) u hb).trans Finset.subset_union_right
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp only [subterms_aenc, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | rfl | ha
      · exact Finset.Subset.refl _
      · simp
      · simp
      · exact ih a (by omega) u ha
    | xor ts =>
      rw [subterms_xor_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset] at hu
      rcases hu with rfl | ⟨w, hw, huw⟩
      · exact Finset.Subset.refl _
      · have hlt := treeSize_lt_xor_of_mem_factors hw
        exact (ih w (by omega) u huw).trans (vars_subset_of_mem_factors hw)

theorem var_mem_subterms_of_mem_vars {keyToName : K ↪ N} {t : Term V N K} {x : V}
    (hx : x ∈ t.vars) : Term.var x ∈ subterms keyToName t := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      x ∈ t.vars → Term.var x ∈ subterms keyToName t from
    h t.treeSize t le_rfl hx
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht hx
    cases t with
    | var y => simp only [vars_var, Finset.mem_singleton] at hx; subst hx; simp
    | name _ | pk _ => simp at hx
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp only [vars_pair, Finset.mem_union] at hx
      rw [subterms_pair]
      rcases hx with ha | hb
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih a (by omega) ha))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih b (by omega) hb))
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp only [vars_senc, Finset.mem_union] at hx
      rw [subterms_senc]
      rcases hx with ha | hb
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih a (by omega) ha))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih b (by omega) hb))
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp only [vars_aenc] at hx
      simp [subterms_aenc, ih a (by omega) hx]
    | xor ts =>
      rw [subterms_xor_eq, factors_xor]
      have hlist : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          x ∈ varsList l →
          Term.var x ∈ (factorsList l).toFinset.biUnion (subterms keyToName) := by
        intro l hl hxl
        induction l with
        | nil => simp [varsList] at hxl
        | cons w ws ihw =>
          simp only [varsList, Finset.mem_union] at hxl
          simp only [factorsList_cons, Multiset.toFinset_add, Finset.union_biUnion,
            Finset.mem_union]
          rcases hxl with hw | hws
          · left
            have hmem := ih w (hl w List.mem_cons_self) hw
            cases w with
            | xor ls =>
              rw [subterms_xor_eq] at hmem
              simp only [Finset.mem_insert] at hmem
              rcases hmem with h_eq | hbi
              · cases h_eq
              · exact hbi
            | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
              exact Finset.mem_biUnion.mpr ⟨_, by simp, hmem⟩
          · right
            exact ihw (fun a ha => hl a (List.mem_cons_of_mem w ha)) hws
      exact Finset.mem_insert_of_mem
        (hlist ts (fun w hw => by have := treeSize_lt_xor hw; omega) hx)

theorem vars_nf_subset (zero : N) (t : Term V N K) : (nf zero t).vars ⊆ t.vars := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      (nf zero t).vars ⊆ t.vars ∧ ∀ u ∈ stdFactors zero (nf zero t), u.vars ⊆ t.vars from
    (h t.treeSize t le_rfl).1
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var x =>
      refine ⟨by simp, fun u hu => ?_⟩
      simp only [nf_var, stdFactors_var, Finset.mem_singleton] at hu; subst hu
      exact Finset.Subset.refl _
    | name m =>
      refine ⟨by simp, fun u hu => ?_⟩
      simp only [nf_name, stdFactors_name] at hu
      split_ifs at hu with hm
      · simp at hu
      · simp only [Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.refl _
    | pk k =>
      refine ⟨by simp, fun u hu => ?_⟩
      simp only [nf_pk, stdFactors_pk, Finset.mem_singleton] at hu; subst hu
      exact Finset.Subset.refl _
    | pair a b =>
      simp only [treeSize_pair] at ht
      have hsub : (nf zero (.pair a b)).vars ⊆ (Term.pair a b).vars := by
        simpa [nf_pair, vars_pair] using
          Finset.union_subset_union (ih a (by omega)).1 (ih b (by omega)).1
      refine ⟨hsub, fun u hu => ?_⟩
      simp only [nf_pair, stdFactors_pair, Finset.mem_singleton] at hu; subst hu
      simpa [nf_pair] using hsub
    | senc a b =>
      simp only [treeSize_senc] at ht
      have hsub : (nf zero (.senc a b)).vars ⊆ (Term.senc a b).vars := by
        simpa [nf_senc, vars_senc] using
          Finset.union_subset_union (ih a (by omega)).1 (ih b (by omega)).1
      refine ⟨hsub, fun u hu => ?_⟩
      simp only [nf_senc, stdFactors_senc, Finset.mem_singleton] at hu; subst hu
      simpa [nf_senc] using hsub
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      have hsub : (nf zero (.aenc a k)).vars ⊆ (Term.aenc a k).vars := by
        simpa [nf_aenc, vars_aenc] using (ih a (by omega)).1
      refine ⟨hsub, fun u hu => ?_⟩
      simp only [nf_aenc, stdFactors_aenc, Finset.mem_singleton] at hu; subst hu
      simpa [nf_aenc] using hsub
    | xor ts =>
      have hset : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) →
          ∀ u ∈ nfXorSet zero l, u.vars ⊆ varsList l := by
        intro l hl u hu
        induction l with
        | nil => simp at hu
        | cons w ws ihw =>
          simp only [nfXorSet_cons, Finset.mem_symmDiff] at hu
          simp only [varsList]
          rcases hu with ⟨hw, _⟩ | ⟨hws, _⟩
          · exact ((ih w (hl w List.mem_cons_self)).2 u hw).trans Finset.subset_union_left
          · exact (ihw (fun a ha => hl a (List.mem_cons_of_mem w ha)) hws).trans
              Finset.subset_union_right
      have hts := hset ts (fun w hw => by have := treeSize_lt_xor hw; omega)
      have hsf : ∀ u ∈ stdFactors zero (nf zero (.xor ts)), u.vars ⊆ (Term.xor ts).vars := by
        rw [stdFactors_nf_xor]; simpa [vars] using hts
      refine ⟨?_, hsf⟩
      rw [nf_xor, mkXor_eq_mkMultisetXor]
      generalize hl : (nfXorSet zero ts).sort (· ≤ ·) = sl
      have hmem : ∀ u, u ∈ sl → u.vars ⊆ (Term.xor ts).vars := fun u hu => by
        have h1 := hts u (by rw [← Finset.mem_sort (r := (· ≤ ·)), hl]; exact hu)
        simpa [vars] using h1
      match sl with
      | [] => simp
      | [u] => simpa using hmem u List.mem_cons_self
      | a :: b :: rest =>
        rw [mkMultisetXor_cons_cons]
        have hvl : ∀ l' : List (Term V N K), (∀ u ∈ l', u.vars ⊆ (Term.xor ts).vars) →
            varsList l' ⊆ (Term.xor ts).vars := by
          intro l' hl'
          induction l' with
          | nil => exact Finset.empty_subset _
          | cons c cs ihc =>
            exact Finset.union_subset (hl' c List.mem_cons_self)
              (ihc (fun d hd => hl' d (List.mem_cons_of_mem c hd)))
        simpa [vars] using hvl (a :: b :: rest) hmem

/-! ### Normalization and substitution interaction (`cor:normintsub` 1) -/

/-- Auxiliary distributivity of `nf ∘ mapVar g` over arbitrary `Term.xor`. -/
theorem nf_mapVar_xor (zero : N) (g : V → Term V N K) (ts : List (Term V N K)) :
    nf zero (mapVar g (.xor ts)) = nf zero (.xor (ts.map (fun t => nf zero (mapVar g t)))) := by
  rw [mapVar_xor, nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- General form of `nf(nf(t)σ) = nf(tσ)` for any variable map `g` and arbitrary term `t`. -/
theorem nf_mapVar_nf (zero : N) (g : V → Term V N K) (t : Term V N K) :
    nf zero (mapVar g (nf zero t)) = nf zero (mapVar g t) := by
  suffices h : ∀ n (t : Term V N K), t.treeSize ≤ n →
      nf zero (mapVar g (nf zero t)) = nf zero (mapVar g t) from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var _ => simp
    | name _ => simp
    | pk _ => simp
    | pair a b =>
      simp only [treeSize_pair] at ht
      simp only [nf_pair, mapVar_pair, ih a (by omega), ih b (by omega)]
    | senc a b =>
      simp only [treeSize_senc] at ht
      simp only [nf_senc, mapVar_senc, ih a (by omega), ih b (by omega)]
    | aenc a k =>
      simp only [treeSize_aenc] at ht
      simp only [nf_aenc, mapVar_aenc, ih a (by omega)]
    | xor ts =>
      let f : Term V N K → Term V N K := fun u => nf zero (mapVar g u)
      have hf : ∀ M : List (Term V N K), (∀ u ∈ M, u.IsStandard ∧ IsNormalized zero u) →
          f (mkMultisetXor zero M) = nf zero (.xor (M.map f)) := by
        intro M _
        cases M with
        | nil => simp [f]
        | cons a l =>
          cases l with
          | nil => simp [f, nf_xor_singleton]
          | cons b rest =>
            rw [mkMultisetXor_cons_cons]
            exact nf_mapVar_xor zero g (a :: b :: rest)
      have hts_eq : nf zero (.xor ts) = nf zero (.xor ((nfXorSet zero ts).sort (· ≤ ·))) := by
        rw [nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
        have hnd := (nfXorSet zero ts).sort_nodup (· ≤ ·)
        have hspec : ∀ u ∈ (nfXorSet zero ts).sort (· ≤ ·),
            u.IsStandard ∧ u ≠ .name zero ∧ IsNormalized zero u := by
          intro u hu
          have hmem : u ∈ stdFactors zero (nf zero (.xor ts)) := by
            rw [stdFactors_nf_xor]; exact (Finset.mem_sort _).mp hu
          exact stdFactors_nf_spec hmem
        rw [nfXorSet_of_nodup_standard hnd hspec]
        ext u
        rw [List.mem_toFinset]
        exact (Finset.mem_sort (· ≤ ·)).symm
      have h1 : f (nf zero (.xor ts)) =
          nf zero (.xor (((nfXorSet zero ts).sort (· ≤ ·)).map f)) := by
        have hB := func_nf_xor hf ((nfXorSet zero ts).sort (· ≤ ·)) (fun u hu => by
          have hmem : u ∈ stdFactors zero (nf zero (.xor ts)) := by
            rw [stdFactors_nf_xor]; exact (Finset.mem_sort _).mp hu
          exact ⟨(stdFactors_nf_spec hmem).1, (stdFactors_nf_spec hmem).2.2⟩)
        rw [← hts_eq] at hB
        exact hB
      change f (nf zero (.xor ts)) = nf zero (mapVar g (.xor ts))
      rw [h1, nf_mapVar_xor, nf_eq_iff_stdFactors_eq, stdFactors_nf_xor, stdFactors_nf_xor]
      rw [nfXorSet_map_eq_symmDiffBiFold_of_nodup f (Finset.sort_nodup _ _)]
      have hBset : ((nfXorSet zero ts).sort (· ≤ ·)).toFinset = nfXorSet zero ts := by
        ext u
        rw [List.mem_toFinset]
        exact Finset.mem_sort (· ≤ ·)
      rw [hBset]
      have hfold : ∀ l : List (Term V N K), (∀ u ∈ l, u.treeSize ≤ n) →
          symmDiffBiFold (nfXorSet zero l) (fun u => stdFactors zero (nf zero (f u))) =
            nfXorSet zero (l.map f) := by
        intro l hl
        induction l with
        | nil => simp [symmDiffBiFold_empty]
        | cons a as iha =>
          simp only [List.map_cons, nfXorSet_cons]
          have ha_lt := hl a List.mem_cons_self
          rw [symmDiffBiFold_symmDiff, iha (fun b hb => hl b (List.mem_cons_of_mem a hb))]
          congr 1
          have ha_eq : f (nf zero a) = f a := by
            simp only [f]; exact ih a ha_lt
          have hB_a : f (nf zero a) =
              nf zero (.xor (((stdFactors zero (nf zero a)).sort (· ≤ ·)).map f)) := by
            have hspec_a : ∀ u ∈ (stdFactors zero (nf zero a)).sort (· ≤ ·),
                u.IsStandard ∧ IsNormalized zero u := fun u hu => by
              have hmem := (Finset.mem_sort (· ≤ ·)).mp hu
              exact ⟨(stdFactors_nf_spec hmem).1, (stdFactors_nf_spec hmem).2.2⟩
            have hmk := mkXor_stdFactors_of_isNormalized (isNormalized_nf zero a)
            rw [mkXor_eq_mkMultisetXor] at hmk
            conv_lhs => rw [← hmk]
            exact hf _ hspec_a
          rw [← ha_eq, hB_a, nf_nf, stdFactors_nf_xor,
            nfXorSet_map_eq_symmDiffBiFold_of_nodup f (Finset.sort_nodup _ _)]
          have hset_a : ((stdFactors zero (nf zero a)).sort (· ≤ ·)).toFinset =
              stdFactors zero (nf zero a) := by
            ext u
            rw [List.mem_toFinset]
            exact Finset.mem_sort (· ≤ ·)
          rw [hset_a]
      exact hfold ts (fun u hu => by have := treeSize_lt_xor hu; omega)

end Ordered

end Term

/-! ### Finite-domain substitutions (`main.tex:245–250`) -/

/-- A finite-domain substitution `σ : V → Term V N K` (`main.tex:245–249`). Outside `dom`, every
variable is fixed (`toFun x = .var x`). -/
@[ext]
structure Subst (V : Type u) (N : Type v) (K : Type w) where
  /-- Finite domain `dom(σ)`. -/
  dom : Finset V
  /-- Underlying mapping on variables. -/
  toFun : V → Term V N K
  /-- Variables outside `dom(σ)` map to themselves. -/
  map_notMem : ∀ x ∉ dom, toFun x = .var x

namespace Subst

variable {V : Type u} {N : Type v} {K : Type w}

/-- Construct a substitution with finite domain `dom` from an arbitrary function `f`. -/
def ofFun [DecidableEq V] (dom : Finset V) (f : V → Term V N K) : Subst V N K where
  dom := dom
  toFun := fun x => if x ∈ dom then f x else .var x
  map_notMem := fun x hx => by simp [hx]

@[simp] theorem ofFun_dom [DecidableEq V] (dom : Finset V) (f : V → Term V N K) :
    (ofFun dom f).dom = dom := by simp [ofFun]

theorem ofFun_apply_of_mem [DecidableEq V] {dom : Finset V} {f : V → Term V N K} {x : V}
    (hx : x ∈ dom) : (ofFun dom f).toFun x = f x := by
  simp [ofFun, hx]

/-- Apply substitution `σ` to a term `t` (`tσ`, `main.tex:246–248`). -/
def apply (σ : Subst V N K) (t : Term V N K) : Term V N K :=
  Term.mapVar σ.toFun t

/-- Apply substitution `σ` to a finite set of terms `Xσ` (`main.tex:249`). -/
def applySet [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (σ : Subst V N K) (X : Finset (Term V N K)) : Finset (Term V N K) :=
  X.image σ.apply

/-- Normalized image `nf(Xσ)` of a finite set of terms under `σ`. -/
def nfApplySet [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (zero : N) (σ : Subst V N K) (X : Finset (Term V N K)) : Finset (Term V N K) :=
  X.image (fun t => Term.nf zero (σ.apply t))

/-- A substitution is *ground* if `σ(x) ∈ G` for all `x ∈ dom(σ)` (`main.tex:245`). -/
@[expose] def IsGround [DecidableEq V] (σ : Subst V N K) : Prop :=
  ∀ x ∈ σ.dom, (σ.toFun x).IsGround

/-- A substitution is *normalized* if `σ(x)` is normalized for all `x ∈ dom(σ)`
(`main.tex:245`). -/
@[expose] def IsNormalized [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (zero : N) (σ : Subst V N K) : Prop :=
  ∀ x ∈ σ.dom, Term.IsNormalized zero (σ.toFun x)

/-- DAG size `‖σ‖ = |st({σ(x) | x ∈ dom(σ)})|` of a substitution (`main.tex:249`). -/
def dagSize [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (keyToName : K ↪ N) (σ : Subst V N K) : ℕ :=
  (Term.subtermsSet keyToName (σ.dom.image σ.toFun)).card

theorem mem_applySet [LinearOrder V] [LinearOrder N] [LinearOrder K]
    {σ : Subst V N K} {X : Finset (Term V N K)} {u : Term V N K} :
    u ∈ σ.applySet X ↔ ∃ t ∈ X, σ.apply t = u := by
  simp [applySet]

theorem mem_nfApplySet [LinearOrder V] [LinearOrder N] [LinearOrder K]
    {zero : N} {σ : Subst V N K} {X : Finset (Term V N K)} {u : Term V N K} :
    u ∈ σ.nfApplySet zero X ↔ ∃ t ∈ X, Term.nf zero (σ.apply t) = u := by
  simp [nfApplySet]

theorem nfApplySet_union [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (zero : N) (σ : Subst V N K) (X Y : Finset (Term V N K)) :
    σ.nfApplySet zero (X ∪ Y) = σ.nfApplySet zero X ∪ σ.nfApplySet zero Y := by
  simp [nfApplySet, Finset.image_union]

theorem nfApplySet_insert [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (zero : N) (σ : Subst V N K) (t : Term V N K) (X : Finset (Term V N K)) :
    σ.nfApplySet zero (insert t X) = insert (Term.nf zero (σ.apply t)) (σ.nfApplySet zero X) := by
  simp [nfApplySet]

theorem nfApplySet_mono [LinearOrder V] [LinearOrder N] [LinearOrder K]
    {zero : N} {σ : Subst V N K} {X Y : Finset (Term V N K)} (h : X ⊆ Y) :
    σ.nfApplySet zero X ⊆ σ.nfApplySet zero Y :=
  Finset.image_subset_image h

theorem dagSize_eq [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (keyToName : K ↪ N) (σ : Subst V N K) :
    σ.dagSize keyToName = (Term.subtermsSet keyToName (σ.dom.image σ.toFun)).card := by
  simp [dagSize]

theorem vars_apply [DecidableEq V] (σ : Subst V N K) (t : Term V N K) :
    (σ.apply t).vars = t.vars.biUnion (fun x => (σ.toFun x).vars) :=
  Term.vars_mapVar σ.toFun t

theorem nf_apply_nf [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (zero : N) (σ : Subst V N K) (t : Term V N K) :
    Term.nf zero (σ.apply (Term.nf zero t)) = Term.nf zero (σ.apply t) :=
  Term.nf_mapVar_nf zero σ.toFun t

@[simp] theorem apply_var (σ : Subst V N K) (x : V) : σ.apply (.var x) = σ.toFun x := by
  simp [apply]
@[simp] theorem apply_name (σ : Subst V N K) (m : N) : σ.apply (.name m) = .name m := by
  simp [apply]
@[simp] theorem apply_pk (σ : Subst V N K) (k : K) : σ.apply (.pk k) = .pk k := by
  simp [apply]
@[simp] theorem apply_pair (σ : Subst V N K) (u v : Term V N K) :
    σ.apply (.pair u v) = .pair (σ.apply u) (σ.apply v) := by simp [apply]
@[simp] theorem apply_senc (σ : Subst V N K) (u v : Term V N K) :
    σ.apply (.senc u v) = .senc (σ.apply u) (σ.apply v) := by simp [apply]
@[simp] theorem apply_aenc (σ : Subst V N K) (u : Term V N K) (k : K) :
    σ.apply (.aenc u k) = .aenc (σ.apply u) k := by simp [apply]
theorem apply_xor (σ : Subst V N K) (ts : List (Term V N K)) :
    σ.apply (.xor ts) = .xor (ts.map σ.apply) :=
  Term.mapVar_xor σ.toFun ts

theorem isGround_apply [DecidableEq V]
    {σ : Subst V N K} {t : Term V N K} (hg : σ.IsGround) (hdom : t.vars ⊆ σ.dom) :
    (σ.apply t).IsGround := by
  simp only [Term.IsGround, apply, Term.vars_mapVar, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
  have hgx : (σ.toFun x).vars = ∅ := hg x (hdom hx)
  rw [hgx] at hyx
  exact Finset.notMem_empty y hyx

theorem apply_eq_self_of_isGround [DecidableEq V]
    (σ : Subst V N K) {t : Term V N K} (ht : t.IsGround) :
    σ.apply t = t :=
  Term.mapVar_eq_self_of_isGround σ.toFun ht

/-- **Corollary `cor:normintsub` (1)** (`main.tex:551–557`), extended to arbitrary term lists:
`nf(nf(t₁ ⊕ ⋯ ⊕ tₙ)σ) = nf(nf(t₁σ) ⊕ ⋯ ⊕ nf(tₙσ))`. -/
theorem nf_apply_nf_xor [LinearOrder V] [LinearOrder N] [LinearOrder K]
    (zero : N) (σ : Subst V N K) (ts : List (Term V N K)) :
    Term.nf zero (σ.apply (Term.nf zero (.xor ts))) =
      Term.nf zero (.xor (ts.map (fun t => Term.nf zero (σ.apply t)))) := by
  rw [apply, Term.nf_mapVar_nf, Term.nf_mapVar_xor]
  rfl

end Subst

end Papers.arxiv_2506_24072
