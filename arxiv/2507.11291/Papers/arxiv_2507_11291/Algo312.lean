module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Prelims
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An $O(\sqrt{n \log n})$-Space Algorithm for `312`-PPM and `132`-PPM

This module formalizes Section 5.1 (`sec:ppm:algo-312`, Algorithm `alg:312` and its invariant
lemma at `main.tex:786-875`) of Benjamin Aram Berendsohn, *Permutation patterns in streams*
(`arXiv:2507.11291`).

## Main results

* `alg312`: explicit 1-pass streaming algorithm `alg:312` (`main.tex:786`) with state type
  `State312 n k`.
* `alg312_inv_prefix`: invariant Lemma (`main.tex:824`) showing that `Inv312` holds after every
  prefix of a permutation stream.
* `solvableInSpace_pat312_ppm_param`: for any parameter $k \ge 1$, `312-PPM_n` is 1-pass solvable
  using at most $1 + \lceil \log_2 n \rceil + k + (2 \lceil \log_2 n \rceil + 1) \lfloor n / k
  \rfloor$ bits ($n \ge 2$).
* `solvableInSpace_pat312_ppm`, `solvableInSpace_pat132_ppm`: choosing
  $k = \lfloor \sqrt{n \lceil \log_2 n \rceil} \rfloor$ yields an explicit
  $15 \lfloor \sqrt{n \lceil \log_2 n \rceil} \rfloor$-bit 1-pass streaming algorithm for
  `312-PPM_n` and (via Lemma `p:complement`) for `132-PPM_n` for all $n \ge 2$ (and $0$ bits for
  $n < 2$).
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming

/-! ### Finite-state encoding of Algorithm `alg:312` -/

/-- State type of Algorithm `alg:312` (`main.tex:786`): `init` before the first element,
`reported` once an occurrence of `312` is detected, or `running h A D` storing the maximum
`h : Fin n` seen so far, a `k`-bit window `A : Fin k → Bool` for `{h - k + 1, ..., h}`, and a
set `D` of at most `n / k` disjoint decreasing pairs. -/
inductive State312 (n k : ℕ) where
  | init
  | reported
  | running (h : Fin n) (A : Fin k → Bool)
      (D : { D : Finset (Fin n × Fin n) // D.card ≤ n / k })
  deriving DecidableEq

private def state312Equiv (n k : ℕ) :
    State312 n k ≃
      Unit ⊕ Unit ⊕
        (Fin n × (Fin k → Bool) × { D : Finset (Fin n × Fin n) // D.card ≤ n / k }) where
  toFun
    | .init => Sum.inl ()
    | .reported => Sum.inr (Sum.inl ())
    | .running h A D => Sum.inr (Sum.inr (h, A, D))
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl ()) => .reported
    | Sum.inr (Sum.inr (h, A, D)) => .running h A D
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | ⟨h, A, D⟩ <;> rfl

private noncomputable instance instFintypeState312 (n k : ℕ) : Fintype (State312 n k) :=
  Fintype.ofEquiv _ (state312Equiv n k).symm

/-- Any family of subsets of a finite type `α` of size at most `m` has cardinality at most
`(Fintype.card α + 1) ^ m` (via surjection from `Fin m → Option α`). -/
private theorem card_finset_card_le {α : Type*} [Fintype α] (m : ℕ) :
    Fintype.card { s : Finset α // s.card ≤ m } ≤ (Fintype.card α + 1) ^ m := by
  classical
  let enc : (Fin m → Option α) → Finset α := fun f ↦
    Finset.univ.biUnion fun i ↦ (f i).toFinset
  have henc_card : ∀ f : Fin m → Option α, (enc f).card ≤ m := fun f ↦ by
    calc
      (enc f).card ≤ ∑ i : Fin m, ((f i).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ by cases f i <;> simp
      _ = m := by simp
  let φ : (Fin m → Option α) → { s : Finset α // s.card ≤ m } :=
    fun f ↦ ⟨enc f, henc_card f⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨s, hs⟩
    let L := s.toList
    have hL_len : L.length = s.card := Finset.length_toList s
    let f : Fin m → Option α := fun i ↦
      if hi : i.val < L.length then some (L[i.val]'hi) else none
    refine ⟨f, Subtype.ext ?_⟩
    ext x
    simp only [φ, enc, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [f] at hi
      split_ifs at hi with hlt
      · cases hi
        exact Finset.mem_toList.mp (List.getElem_mem hlt)
      · cases hi
    · intro hx
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
      have hjL : j < L.length := hj
      refine ⟨⟨j, by omega⟩, ?_⟩
      simp only [f, hjL, ↓reduceDIte]
      exact congrArg some hjeq
  have hle := Fintype.card_le_of_surjective φ hsurj
  simpa [Fintype.card_pi, Fintype.card_option] using hle

/-- Disjoint intervals `[b, a]` of width `a - b ≥ k` inside `Fin n` satisfy `D.card ≤ n / k`. -/
private theorem card_le_div_of_disjoint_pairs {n k : ℕ} (hk : 1 ≤ k)
    (D : Finset (Fin n × Fin n))
    (hgap : ∀ p ∈ D, p.2.val + k ≤ p.1.val)
    (hdisj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → p.1 < q.2 ∨ q.1 < p.2) :
    D.card ≤ n / k := by
  let I : Fin n × Fin n → Finset ℕ := fun p ↦ Finset.Ico p.2.val (p.2.val + k)
  have hsub : D.biUnion I ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
    have hxlt := (Finset.mem_Ico.mp hxp).2
    have hpg := hgap p hp
    have hp1 := p.1.isLt
    exact Finset.mem_range.mpr (by omega)
  have hpw : Set.PairwiseDisjoint (D : Set (Fin n × Fin n)) I := by
    intro p hp q hq hpq
    change Disjoint (I p) (I q)
    rw [Finset.disjoint_left]
    intro x hxp hxq
    have hx1 := Finset.mem_Ico.mp hxp
    have hx2 := Finset.mem_Ico.mp hxq
    have hpg := hgap p hp
    have hqg := hgap q hq
    rcases hdisj p hp q hq hpq with h1 | h2
    · have : p.1.val < q.2.val := h1; omega
    · have : q.1.val < p.2.val := h2; omega
  have hmul : D.card * k ≤ n := by
    calc
      D.card * k = ∑ p ∈ D, (I p).card := by
        simp [I, Nat.card_Ico]
      _ = (D.biUnion I).card := (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hsub
      _ = n := Finset.card_range n
  exact (Nat.le_div_iff_mul_le hk).mpr hmul

/-- Explicit streaming algorithm `alg:312` (`main.tex:786`) with parameter `k ≥ 1`. -/
def alg312 (n k : ℕ) : Algorithm (State312 n k) (Fin n) Bool where
  init := .init
  update st v :=
    match st with
    | .init =>
      .running v (fun j ↦ decide (j.val = 0)) ⟨∅, Nat.zero_le _⟩
    | .reported => .reported
    | .running h A ⟨D, _⟩ =>
      if ∃ p ∈ D, p.2 < v ∧ v < p.1 then
        .reported
      else if hgt : h < v then
        let shift := v.val - h.val
        let A' : Fin k → Bool := fun j ↦
          if j.val = 0 then true
          else if hsh : shift ≤ j.val then A ⟨j.val - shift, by omega⟩
          else false
        .running v A' ⟨D, ‹D.card ≤ n / k›⟩
      else if hwin : h.val - v.val < k then
        if ∃ j_a j_c : Fin k, A j_a = true ∧ A j_c = false ∧
            j_a < j_c ∧ j_c.val < h.val - v.val then
          .reported
        else
          let A' : Fin k → Bool := fun j ↦
            if j.val = h.val - v.val then true else A j
          .running h A' ⟨D, ‹D.card ≤ n / k›⟩
      else
        let D' := insert (h, v) (D.filter fun p ↦ ¬ (v < p.2))
        if hcard : D'.card ≤ n / k then
          .running h A ⟨D', hcard⟩
        else
          .reported
  output st :=
    match st with
    | .reported => true
    | _ => false

/-! ### Invariants (i)–(vi) (`main.tex:812-857`) -/

/-- `(a, b)` occurs as a decreasing pair in `σ` (`a` appears strictly before `b` and `b < a`). -/
def IsDescPairIn {n : ℕ} (σ : List (Fin n)) (a b : Fin n) : Prop :=
  b < a ∧ ∃ i j : Fin σ.length, i < j ∧ σ[i] = a ∧ σ[j] = b

/-- `(a, b, c)` is a `312` occurrence in `τ` with `a` and `b` lying in the prefix `σ` of `τ`
(`a` before `b` in `σ`, `c` after `b` in `τ`, and `b < c < a`). -/
def Has312Prefix {n : ℕ} (τ σ : List (Fin n)) (a b c : Fin n) : Prop :=
  b < c ∧ c < a ∧
    ∃ i₀ i₁ i₂ : Fin τ.length,
      i₀ < i₁ ∧ i₁ < i₂ ∧ i₁.val < σ.length ∧ τ[i₀] = a ∧ τ[i₁] = b ∧ τ[i₂] = c

/-- Combined invariant (`main.tex:812-822`) after processing prefix `σ` of permutation `τ`. -/
def Inv312 {n k : ℕ} (τ σ : List (Fin n)) (st : State312 n k) : Prop :=
  match st with
  | .init => σ = []
  | .reported => ContainsPattern pat312 τ
  | .running h A ⟨D, _⟩ =>
    σ ≠ [] ∧
    (h ∈ σ ∧ ∀ x ∈ σ, x ≤ h) ∧
    (∀ j : Fin k, A j = true ↔ (j.val ≤ h.val ∧ ⟨h.val - j.val, by omega⟩ ∈ σ)) ∧
    (∀ a b c : Fin n, Has312Prefix τ σ a b c → b.val + k ≤ h.val) ∧
    (∀ p ∈ D, p.2.val + k ≤ p.1.val ∧ IsDescPairIn σ p.1 p.2) ∧
    (∀ p ∈ D, ∀ q ∈ D, p ≠ q → p.1 < q.2 ∨ q.1 < p.2) ∧
    (∀ a b c : Fin n, Has312Prefix τ σ a b c → ∃ p ∈ D, a ≤ p.1 ∧ p.2 ≤ b)

/-- Lemma (`main.tex:824`): `Inv312` holds after reading any prefix `σ` of any permutation
`τ ∈ S_n` (`τ = σ ++ rest`). -/
theorem alg312_inv_prefix {n k : ℕ} (hk : 1 ≤ k) {τ : List (Fin n)}
    (hτ : IsPermStream n τ) :
    ∀ σ rest : List (Fin n), τ = σ ++ rest → Inv312 τ σ ((alg312 n k).state σ) := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil =>
    intro rest _
    exact rfl
  | append_singleton σ v ih =>
    intro rest hsplit
    have hsplit_prev : τ = σ ++ (v :: rest) := by simpa [List.append_assoc] using hsplit
    have hinv := ih (v :: rest) hsplit_prev
    have hnd : τ.Nodup := isSeqStream_iff_nodup.mp hτ.isSeqStream
    have hv_not_σ : v ∉ σ := by
      rw [hsplit_prev, List.nodup_append] at hnd
      intro hv
      exact hnd.2.2 v hv v List.mem_cons_self rfl
    have hmem_rest_of_not : ∀ x : Fin n, x ∉ σ → x ≠ v → x ∈ rest := by
      intro x hxσ hxv
      have hxτ : x ∈ τ := hτ.mem x
      rw [hsplit_prev, List.mem_append, List.mem_cons] at hxτ
      rcases hxτ with h1 | rfl | h2
      · exact absurd h1 hxσ
      · exact absurd rfl hxv
      · exact h2
    have hprefix_get : ∀ (i : ℕ) (hi : i < σ.length),
        τ[i]'(by rw [hsplit_prev]; simp; omega) = σ[i]'hi :=
      fun i hi ↦ by simp only [hsplit_prev, List.getElem_append_left hi]
    have hv_at : τ[σ.length]'(by rw [hsplit_prev]; simp) = v := by
      simp [hsplit_prev]
    have hdesc_mono : ∀ a b : Fin n, IsDescPairIn σ a b → IsDescPairIn (σ ++ [v]) a b := by
      rintro a b ⟨hba, i, j, hij, hi, hj⟩
      exact ⟨hba, ⟨i.val, by simp⟩, ⟨j.val, by simp⟩, hij,
        by simpa [Fin.getElem_fin, List.getElem_append_left i.isLt] using hi,
        by simpa [Fin.getElem_fin, List.getElem_append_left j.isLt] using hj⟩
    have h312_of_desc_v : ∀ a b : Fin n, IsDescPairIn σ a b → b < v → v < a →
        ContainsPattern pat312 τ := by
      rintro a b ⟨_, i, j, hij, hi, hj⟩ hbv hva
      rw [containsPattern_pat312_iff]
      refine ⟨⟨i.val, by rw [hsplit_prev]; simp; omega⟩,
        ⟨j.val, by rw [hsplit_prev]; simp; omega⟩,
        ⟨σ.length, by rw [hsplit_prev]; simp⟩, hij, j.isLt, ?_, ?_⟩
      · simp only [Fin.getElem_fin, hprefix_get j.val j.isLt, hv_at]
        rw [← Fin.getElem_fin, hj]; exact hbv
      · simp only [Fin.getElem_fin, hprefix_get i.val i.isLt, hv_at]
        rw [← Fin.getElem_fin, hi]; exact hva
    have h312_of_a_v_c : ∀ a c : Fin n, a ∈ σ → c ∉ σ → v < c → c < a →
        ContainsPattern pat312 τ := by
      intro a c ha hc hvc hca
      obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
      have hcv : c ≠ v := ne_of_gt hvc
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (hmem_rest_of_not c hc hcv)
      rw [containsPattern_pat312_iff]
      refine ⟨⟨i, by rw [hsplit_prev]; simp; omega⟩,
        ⟨σ.length, by rw [hsplit_prev]; simp⟩,
        ⟨σ.length + 1 + j, by rw [hsplit_prev]; simp; omega⟩,
        hi, by change σ.length < σ.length + 1 + j; omega, ?_, ?_⟩
      · have hc_at : τ[σ.length + 1 + j]'(by rw [hsplit_prev]; simp; omega) = c := by
          simp only [hsplit_prev,
            List.getElem_append_right (by omega : σ.length ≤ σ.length + 1 + j),
            show σ.length + 1 + j - σ.length = j + 1 by omega, List.getElem_cons_succ, hcj]
        simpa [Fin.getElem_fin, hv_at, hc_at] using hvc
      · have hc_at : τ[σ.length + 1 + j]'(by rw [hsplit_prev]; simp; omega) = c := by
          simp only [hsplit_prev,
            List.getElem_append_right (by omega : σ.length ≤ σ.length + 1 + j),
            show σ.length + 1 + j - σ.length = j + 1 by omega, List.getElem_cons_succ, hcj]
        simpa [Fin.getElem_fin, hprefix_get i hi, hai, hc_at] using hca
    rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    cases hst : (alg312 n k).state σ with
    | init =>
      rw [hst] at hinv
      subst hinv
      change Inv312 τ [v] (.running v (fun j ↦ decide (j.val = 0)) ⟨∅, Nat.zero_le _⟩)
      refine ⟨List.cons_ne_nil _ _, ⟨List.mem_singleton_self v, fun x hx ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.mem_singleton.mp hx]
      · intro j
        simp only [decide_eq_true_eq, List.mem_singleton]
        constructor
        · intro hj0; exact ⟨by omega, Fin.ext (by simp [hj0])⟩
        · rintro ⟨hle, heq⟩
          have hv' := congrArg Fin.val heq
          simp at hv'
          omega
      · intro a b c ⟨_, _, i₀, i₁, _, h01, _, hi1, _, _, _⟩
        simp only [List.length_singleton] at hi1
        have : i₀.val < i₁.val := h01
        omega
      · intro p hp; exact absurd hp (Finset.notMem_empty p)
      · intro p hp; exact absurd hp (Finset.notMem_empty p)
      · intro a b c ⟨_, _, i₀, i₁, _, h01, _, hi1, _, _, _⟩
        simp only [List.length_singleton] at hi1
        have : i₀.val < i₁.val := h01
        omega
    | reported =>
      rw [hst] at hinv
      exact hinv
    | running h A Dsub =>
      rcases Dsub with ⟨D, hDcard⟩
      rw [hst] at hinv
      rcases hinv with ⟨hσ_ne, ⟨hh_mem, hh_max⟩, hA_inv, hno_occ, hD_corr, hD_disj, hD_cov⟩
      -- Helper: any `Has312Prefix τ (σ ++ [v]) a b c` either has `Has312Prefix τ σ a b c`
      -- or has `b = v`, `a ∈ σ`, `c ∉ σ`, `v < c < a`.
      have hsplit_312 : ∀ a b c : Fin n, Has312Prefix τ (σ ++ [v]) a b c →
          Has312Prefix τ σ a b c ∨ (b = v ∧ a ∈ σ ∧ c ∉ σ ∧ v < c ∧ c < a) := by
        rintro a b c ⟨hbc, hca, i₀, i₁, i₂, h01, h12, hi1, ha, hb, hc⟩
        simp only [List.length_append, List.length_singleton] at hi1
        by_cases h1lt : i₁.val < σ.length
        · exact Or.inl ⟨hbc, hca, i₀, i₁, i₂, h01, h12, h1lt, ha, hb, hc⟩
        · right
          have hi1_eq : i₁.val = σ.length := by omega
          have hi0_lt : i₀.val < σ.length := by have : i₀.val < i₁.val := h01; omega
          have hb_eq : b = v := by
            rw [← hb]; simpa [Fin.getElem_fin, hi1_eq] using hv_at
          have ha_mem : a ∈ σ := by
            rw [← ha]
            have h1 := hprefix_get i₀.val hi0_lt
            simp only [Fin.getElem_fin, h1]
            exact List.getElem_mem hi0_lt
          have hc_not : c ∉ σ := by
            intro hc_in
            obtain ⟨m, hm, hmc⟩ := List.getElem_of_mem hc_in
            have hget_m : τ[m]'(by rw [hsplit_prev]; simp; omega) = c := by
              rw [hprefix_get m hm, hmc]
            have hfin : (⟨m, by rw [hsplit_prev]; simp; omega⟩ : Fin τ.length) = i₂ :=
              (List.nodup_iff_injective_getElem.mp hnd) (hget_m.trans hc.symm)
            have : m = i₂.val := congrArg Fin.val hfin
            have : i₁.val < i₂.val := h12
            omega
          exact ⟨hb_eq, ha_mem, hc_not, hb_eq ▸ hbc, hca⟩
      change Inv312 τ (σ ++ [v]) (if ∃ p ∈ D, p.2 < v ∧ v < p.1 then .reported else _)
      by_cases hcheckD : ∃ p ∈ D, p.2 < v ∧ v < p.1
      · simp only [hcheckD, ↓reduceIte]
        rcases hcheckD with ⟨p, hpD, hp2v, hvp1⟩
        exact h312_of_desc_v p.1 p.2 (hD_corr p hpD).2 hp2v hvp1
      · simp only [hcheckD, ↓reduceIte]
        by_cases hgt : h < v
        · simp only [hgt, ↓reduceDIte]
          have hno_b_eq_v : ∀ a b c : Fin n, Has312Prefix τ (σ ++ [v]) a b c →
              Has312Prefix τ σ a b c := by
            intro a b c h312
            rcases hsplit_312 a b c h312 with h1 | ⟨hbv, haσ, -, hvc, hca⟩
            · exact h1
            · exfalso
              have hle : a ≤ h := hh_max a haσ
              exact absurd (lt_trans hgt (lt_of_lt_of_le (lt_trans hvc hca) hle)) (lt_irrefl _)
          refine ⟨by simp, ⟨by simp, fun x hx ↦ ?_⟩, ?_, ?_, ?_, hD_disj, ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · exact le_of_lt (lt_of_le_of_lt (hh_max x h1) hgt)
            · rw [List.mem_singleton.mp h2]
          · intro j
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceIte, Nat.zero_le, Nat.sub_zero, true_and, true_iff]
              exact List.mem_append_right _ (List.mem_singleton_self v)
            · simp only [hj0, ↓reduceIte]
              by_cases hsh : v.val - h.val ≤ j.val
              · simp only [hsh, ↓reduceDIte, hA_inv ⟨j.val - (v.val - h.val), by omega⟩]
                have hvh : h.val < v.val := hgt
                have hsub_eq : v.val - j.val = h.val - (j.val - (v.val - h.val)) := by omega
                have hne_v : (⟨v.val - j.val, by omega⟩ : Fin n) ≠ v := fun heq ↦ by
                  have := congrArg Fin.val heq; simp at this; omega
                constructor
                · rintro ⟨hle, hmem⟩
                  refine ⟨by omega, List.mem_append_left _ ?_⟩
                  convert hmem using 1
                  exact Fin.ext (by simp [hsub_eq])
                · rintro ⟨hle, hmem⟩
                  rcases List.mem_append.mp hmem with h1 | h2
                  · refine ⟨by omega, ?_⟩
                    convert h1 using 1
                    exact Fin.ext (by simp [hsub_eq])
                  · exact absurd (List.mem_singleton.mp h2) hne_v
              · simp only [hsh, ↓reduceDIte, Bool.false_eq_true, false_iff]
                rintro ⟨hle, hmem⟩
                have hvh : h.val < v.val := hgt
                rcases List.mem_append.mp hmem with h1 | h2
                · have hle_h : v.val - j.val ≤ h.val := hh_max _ h1
                  omega
                · have heq := congrArg Fin.val (List.mem_singleton.mp h2)
                  simp at heq
                  omega
          · intro a b c h312
            have h1 := hno_occ a b c (hno_b_eq_v a b c h312)
            have : h.val < v.val := hgt
            omega
          · intro p hp
            exact ⟨(hD_corr p hp).1, hdesc_mono p.1 p.2 (hD_corr p hp).2⟩
          · intro a b c h312
            exact hD_cov a b c (hno_b_eq_v a b c h312)
        · simp only [hgt, ↓reduceDIte]
          have hv_lt_h : v < h := lt_of_le_of_ne (not_lt.mp hgt) (fun e ↦ hv_not_σ (e ▸ hh_mem))
          by_cases hwin : h.val - v.val < k
          · simp only [hwin, ↓reduceDIte]
            by_cases hrep : ∃ j_a j_c : Fin k, A j_a = true ∧ A j_c = false ∧
                j_a < j_c ∧ j_c.val < h.val - v.val
            · simp only [hrep, ↓reduceIte]
              rcases hrep with ⟨j_a, j_c, hAa, hAc, hjac, hjcv⟩
              have hja_le : j_a.val ≤ h.val := ((hA_inv j_a).mp hAa).1
              have ha_mem : (⟨h.val - j_a.val, by omega⟩ : Fin n) ∈ σ := ((hA_inv j_a).mp hAa).2
              have hjc_le : j_c.val ≤ h.val := by omega
              have hc_not : (⟨h.val - j_c.val, by omega⟩ : Fin n) ∉ σ := fun hmem ↦ by
                have ht : A j_c = true := (hA_inv j_c).mpr ⟨hjc_le, hmem⟩
                rw [hAc] at ht; cases ht
              have hlt1 : v < ⟨h.val - j_c.val, by omega⟩ := by
                change v.val < h.val - j_c.val; omega
              have hlt2 : (⟨h.val - j_c.val, by omega⟩ : Fin n) < ⟨h.val - j_a.val, by omega⟩ := by
                change h.val - j_c.val < h.val - j_a.val
                have : j_a.val < j_c.val := hjac
                omega
              exact h312_of_a_v_c _ _ ha_mem hc_not hlt1 hlt2
            · simp only [hrep, ↓reduceIte]
              have hno_b_eq_v : ∀ a b c : Fin n, Has312Prefix τ (σ ++ [v]) a b c →
                  Has312Prefix τ σ a b c := by
                intro a b c h312
                rcases hsplit_312 a b c h312 with h1 | ⟨hbv, haσ, hcσ, hvc, hca⟩
                · exact h1
                · exfalso
                  have ha_le : a.val ≤ h.val := hh_max a haσ
                  have hvc' : v.val < c.val := hvc
                  have hca' : c.val < a.val := hca
                  let j_a : Fin k := ⟨h.val - a.val, by omega⟩
                  let j_c : Fin k := ⟨h.val - c.val, by omega⟩
                  have hja_le : j_a.val ≤ h.val := by change h.val - a.val ≤ h.val; omega
                  have hja_eq : (⟨h.val - j_a.val, by omega⟩ : Fin n) = a :=
                    Fin.ext (by change h.val - (h.val - a.val) = a.val; omega)
                  have hAa : A j_a = true := (hA_inv j_a).mpr ⟨hja_le, by rwa [hja_eq]⟩
                  have hAc : A j_c = false := by
                    cases hval : A j_c
                    · rfl
                    · exfalso
                      have hc' := ((hA_inv j_c).mp hval).2
                      have hjc_eq : (⟨h.val - j_c.val, by omega⟩ : Fin n) = c :=
                        Fin.ext (by change h.val - (h.val - c.val) = c.val; omega)
                      rw [hjc_eq] at hc'
                      exact hcσ hc'
                  exact hrep ⟨j_a, j_c, hAa, hAc, by change h.val - a.val < h.val - c.val; omega,
                    by change h.val - c.val < h.val - v.val; omega⟩
              refine ⟨by simp, ⟨List.mem_append_left _ hh_mem, fun x hx ↦ ?_⟩, ?_, ?_, ?_,
                hD_disj, ?_⟩
              · rcases List.mem_append.mp hx with h1 | h2
                · exact hh_max x h1
                · rw [List.mem_singleton.mp h2]; exact hv_lt_h.le
              · intro j
                by_cases hj : j.val = h.val - v.val
                · simp only [hj, ↓reduceIte, true_iff]
                  refine ⟨by omega, List.mem_append_right _ ?_⟩
                  rw [List.mem_singleton]
                  exact Fin.ext (by simp; have : v.val < h.val := hv_lt_h; omega)
                · simp only [hj, ↓reduceIte, hA_inv j]
                  constructor
                  · rintro ⟨hle, hm⟩; exact ⟨hle, List.mem_append_left _ hm⟩
                  · rintro ⟨hle, hm⟩
                    rcases List.mem_append.mp hm with h1 | h2
                    · exact ⟨hle, h1⟩
                    · exfalso
                      have heq := congrArg Fin.val (List.mem_singleton.mp h2)
                      simp at heq
                      omega
              · intro a b c h312; exact hno_occ a b c (hno_b_eq_v a b c h312)
              · intro p hp; exact ⟨(hD_corr p hp).1, hdesc_mono p.1 p.2 (hD_corr p hp).2⟩
              · intro a b c h312; exact hD_cov a b c (hno_b_eq_v a b c h312)
          · simp only [hwin, ↓reduceDIte]
            have hvk : v.val + k ≤ h.val := by have : v.val < h.val := hv_lt_h; omega
            let D' := insert (h, v) (D.filter fun p ↦ ¬ (v < p.2))
            have hD'_corr : ∀ p ∈ D', p.2.val + k ≤ p.1.val ∧ IsDescPairIn (σ ++ [v]) p.1 p.2 := by
              intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · refine ⟨hvk, hv_lt_h, ?_⟩
                obtain ⟨i, hi, hhi⟩ := List.getElem_of_mem hh_mem
                exact ⟨⟨i, by simp; omega⟩, ⟨σ.length, by simp⟩, hi,
                  by simpa [Fin.getElem_fin, List.getElem_append_left hi] using hhi,
                  by simp⟩
              · have hpD := (Finset.mem_filter.mp hp').1
                exact ⟨(hD_corr p hpD).1, hdesc_mono p.1 p.2 (hD_corr p hpD).2⟩
            have hD'_disj : ∀ p ∈ D', ∀ q ∈ D', p ≠ q → p.1 < q.2 ∨ q.1 < p.2 := by
              have hlt_v : ∀ p ∈ D, ¬ (v < p.2) → p.1 < v := by
                intro p hpD hnot
                have hp2_le : p.2 ≤ v := not_lt.mp hnot
                have hp2_mem : p.2 ∈ σ := by
                  rcases (hD_corr p hpD).2 with ⟨_, _, j, _, _, hj⟩
                  rw [← hj]; exact List.getElem_mem j.isLt
                have hp1_mem : p.1 ∈ σ := by
                  rcases (hD_corr p hpD).2 with ⟨_, i, _, _, hi, _⟩
                  rw [← hi]; exact List.getElem_mem i.isLt
                have hp2_lt : p.2 < v := lt_of_le_of_ne hp2_le (fun e ↦ hv_not_σ (e ▸ hp2_mem))
                by_contra hge
                push Not at hge
                have hp1_gt : v < p.1 := lt_of_le_of_ne hge (fun e ↦ hv_not_σ (e.symm ▸ hp1_mem))
                exact hcheckD ⟨p, hpD, hp2_lt, hp1_gt⟩
              intro p hp q hq hpq
              rcases Finset.mem_insert.mp hp with rfl | hp' <;>
                rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact absurd rfl hpq
              · have hq1 := Finset.mem_filter.mp hq'
                exact Or.inr (hlt_v q hq1.1 hq1.2)
              · have hp1 := Finset.mem_filter.mp hp'
                exact Or.inl (hlt_v p hp1.1 hp1.2)
              · exact hD_disj p (Finset.mem_filter.mp hp').1 q (Finset.mem_filter.mp hq').1 hpq
            have hcard : (insert (h, v) (D.filter fun p ↦ ¬ (v < p.2))).card ≤ n / k :=
              card_le_div_of_disjoint_pairs hk D' (fun p hp ↦ (hD'_corr p hp).1) hD'_disj
            simp only [hcard, ↓reduceDIte]
            refine ⟨by simp, ⟨List.mem_append_left _ hh_mem, fun x hx ↦ ?_⟩, ?_, ?_,
              hD'_corr, hD'_disj, ?_⟩
            · rcases List.mem_append.mp hx with h1 | h2
              · exact hh_max x h1
              · rw [List.mem_singleton.mp h2]; exact hv_lt_h.le
            · intro j
              rw [hA_inv j]
              constructor
              · rintro ⟨hle, hm⟩; exact ⟨hle, List.mem_append_left _ hm⟩
              · rintro ⟨hle, hm⟩
                rcases List.mem_append.mp hm with h1 | h2
                · exact ⟨hle, h1⟩
                · exfalso
                  have heq := congrArg Fin.val (List.mem_singleton.mp h2)
                  simp at heq
                  omega
            · intro a b c h312
              rcases hsplit_312 a b c h312 with h1 | ⟨rfl, -, -, -, -⟩
              · exact hno_occ a b c h1
              · exact hvk
            · intro a b c h312
              rcases hsplit_312 a b c h312 with h1 | ⟨hbv, haσ, -, -, -⟩
              · obtain ⟨p, hpD, hap1, hp2b⟩ := hD_cov a b c h1
                by_cases hp2v : v < p.2
                · refine ⟨(h, v), Finset.mem_insert_self _ _, ?_,
                    le_of_lt (lt_of_lt_of_le hp2v hp2b)⟩
                  have hp1_mem : p.1 ∈ σ := by
                    rcases (hD_corr p hpD).2 with ⟨_, i, _, _, hi, _⟩
                    rw [← hi]; exact List.getElem_mem i.isLt
                  exact hap1.trans (hh_max p.1 hp1_mem)
                · exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpD, hp2v⟩),
                    hap1, hp2b⟩
              · exact ⟨(h, v), Finset.mem_insert_self _ _, hh_max a haσ, hbv ▸ le_rfl⟩

/-- Correctness and completeness of `alg312` (`main.tex:864-875`): for every `k ≥ 1`, `alg312 n k`
solves `312-PPM_n` in 1 pass. -/
private theorem alg312_solves {n k : ℕ} (hk : 1 ≤ k) :
    SolvesInPasses (alg312 n k) 1 (ppmProblem pat312 n) := by
  refine solvesInPasses_iff.mpr fun τ hτ ↦ ?_
  have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
  rw [repeatStream_one, Algorithm.run, mem_ppmProblem_yes]
  simp only [hτ', true_and]
  constructor
  · intro hout
    have hinv := alg312_inv_prefix hk hτ' τ [] (by simp)
    cases hst : (alg312 n k).state τ with
    | init =>
      rw [hst] at hout
      simp [alg312] at hout
    | reported =>
      rw [hst] at hinv
      exact hinv
    | running h A D =>
      rw [hst] at hout
      simp [alg312] at hout
  · intro hpat
    rw [containsPattern_pat312_iff] at hpat
    rcases hpat with ⟨i₀, i₁, i₂, h01, h12, hv12, hv20⟩
    set σ := τ.take i₂.val
    set c := τ[i₂.val]
    set rest := τ.drop (i₂.val + 1)
    have hsplit : τ = σ ++ c :: rest := by simp [σ, c, rest]
    have hσ_len : σ.length = i₂.val := List.length_take_of_le (le_of_lt i₂.isLt)
    have hinv_pre := alg312_inv_prefix hk hτ' σ (c :: rest) hsplit
    have hstay_rep : ∀ s : List (Fin n), (alg312 n k).stateFrom .reported s = .reported := by
      intro s
      induction s with
      | nil => rfl
      | cons x xs ih => exact ih
    have hst_after_c : (alg312 n k).state (σ ++ [c]) = .reported := by
      rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
      cases hst : (alg312 n k).state σ with
      | init =>
        rw [hst] at hinv_pre
        have hσ_nil : σ = [] := hinv_pre
        have : σ.length = 0 := by simp [hσ_nil]
        have : i₁.val < i₂.val := h12
        omega
      | reported => rfl
      | running h A Dsub =>
        rcases Dsub with ⟨D, hDcard⟩
        rw [hst] at hinv_pre
        rcases hinv_pre with ⟨_, _, _, _, _, _, hD_cov⟩
        have h312 : Has312Prefix τ σ (τ[i₀]) (τ[i₁]) c :=
          ⟨hv12, hv20, i₀, i₁, i₂, h01, h12, by rw [hσ_len]; exact h12, rfl, rfl, rfl⟩
        obtain ⟨p, hpD, ha_le, hb_le⟩ := hD_cov _ _ _ h312
        have htrig : ∃ p ∈ D, p.2 < c ∧ c < p.1 :=
          ⟨p, hpD, lt_of_le_of_lt hb_le hv12, lt_of_lt_of_le hv20 ha_le⟩
        change (if ∃ p ∈ D, p.2 < c ∧ c < p.1 then State312.reported else _) = State312.reported
        simp [htrig]
    have hst_final : (alg312 n k).state τ = .reported := by
      have hsplit2 : τ = (σ ++ [c]) ++ rest := by simpa [List.append_assoc] using hsplit
      rw [hsplit2, Algorithm.state_append, hst_after_c, hstay_rep]
    rw [hst_final]
    rfl

/-! ### Space complexity analysis (`main.tex:859-862`) -/

/-- Parameterized space upper bound for `alg:312` (`main.tex:859`): for any $n \ge 2$ and
$k \ge 1$, `312-PPM_n` is 1-pass solvable in
$1 + \lceil \log_2 n \rceil + k + (2 \lceil \log_2 n \rceil + 1) \lfloor n / k \rfloor$ bits. -/
theorem solvableInSpace_pat312_ppm_param {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    SolvableInSpace (ppmProblem pat312 n) 1
      (1 + Nat.clog 2 n + k + (2 * Nat.clog 2 n + 1) * (n / k)) := by
  refine solvableInSpace_of_fintype (alg312 n k) ?_ (alg312_solves hk)
  set c := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ c := Nat.le_pow_clog (by decide) n
  have hcard_eq : Fintype.card (State312 n k) =
      2 + n * 2 ^ k * Fintype.card { D : Finset (Fin n × Fin n) // D.card ≤ n / k } := by
    rw [Fintype.card_congr (state312Equiv n k)]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_pi, mul_assoc]
    ring
  have hD_le : Fintype.card { D : Finset (Fin n × Fin n) // D.card ≤ n / k } ≤
      (2 ^ (2 * c + 1)) ^ (n / k) := by
    calc
      Fintype.card { D : Finset (Fin n × Fin n) // D.card ≤ n / k }
          ≤ (Fintype.card (Fin n × Fin n) + 1) ^ (n / k) := card_finset_card_le (n / k)
      _ = (n * n + 1) ^ (n / k) := by simp
      _ ≤ (2 ^ (2 * c + 1)) ^ (n / k) := by
        apply Nat.pow_le_pow_left
        have hsq : n * n ≤ 2 ^ c * 2 ^ c := Nat.mul_le_mul hn_le hn_le
        have hpow : 2 ^ (2 * c + 1) = 2 * (2 ^ c * 2 ^ c) := by
          rw [pow_succ, two_mul, pow_add]; ring
        have hpos : 1 ≤ 2 ^ c * 2 ^ c := Nat.mul_pos (by positivity) (by positivity)
        omega
  have hprod_ge : 2 ≤ n * 2 ^ k * (2 ^ (2 * c + 1)) ^ (n / k) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2 : 1 ≤ (2 ^ (2 * c + 1)) ^ (n / k) := Nat.one_le_pow _ _ (by positivity)
    calc
      2 ≤ n := hn
      _ = n * 1 * 1 := by ring
      _ ≤ n * 2 ^ k * (2 ^ (2 * c + 1)) ^ (n / k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2
  rw [hcard_eq]
  calc
    2 + n * 2 ^ k * Fintype.card { D : Finset (Fin n × Fin n) // D.card ≤ n / k }
        ≤ 2 + n * 2 ^ k * (2 ^ (2 * c + 1)) ^ (n / k) := by gcongr
    _ ≤ 2 * (n * 2 ^ k * (2 ^ (2 * c + 1)) ^ (n / k)) := by omega
    _ ≤ 2 * (2 ^ c * 2 ^ k * (2 ^ (2 * c + 1)) ^ (n / k)) := by gcongr
    _ = 2 ^ (1 + c + k + (2 * c + 1) * (n / k)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ']
      congr 1; ring

private theorem clog2_le_self {n : ℕ} (hn : 1 ≤ n) : Nat.clog 2 n ≤ n := by
  refine Nat.clog_le_of_le_pow ?_
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      have := ih (by omega)
      rw [pow_succ]
      omega

/-- Section 5.1 main result (`main.tex:774,860`): `312-PPM_n` is 1-pass solvable in
$15 \lfloor \sqrt{n \lceil \log_2 n \rceil} \rfloor$ bits for every $n \ge 2$ (and in $0$ bits
for $n < 2$). -/
theorem solvableInSpace_pat312_ppm (n : ℕ) :
    SolvableInSpace (ppmProblem pat312 n) 1 (15 * Nat.sqrt (n * Nat.clog 2 n)) := by
  by_cases hn : 2 ≤ n
  · set c := Nat.clog 2 n
    set k := Nat.sqrt (n * c)
    have hc1 : 1 ≤ c := by
      have h0 : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
      omega
    have hcn : c ≤ n := clog2_le_self (by omega)
    have hck : c ≤ k := by
      rw [Nat.le_sqrt]
      exact Nat.mul_le_mul_right c hcn
    have hk1 : 1 ≤ k := le_trans hc1 hck
    have hlt_sq : n * c < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n * c)
    have hmul_le : (n / k) * c ≤ 4 * k := by
      have h1 : (n / k) * c * k ≤ n * c := by
        calc
          (n / k) * c * k = (n / k * k) * c := by ring
          _ ≤ n * c := Nat.mul_le_mul_right c (Nat.div_mul_le_self n k)
      have h2 : (k + 1) * (k + 1) ≤ 4 * k * k := by nlinarith
      have h3 : (n / k) * c * k ≤ (4 * k) * k := le_trans h1 (le_trans (le_of_lt hlt_sq) h2)
      exact Nat.le_of_mul_le_mul_right h3 hk1
    have hbits : 1 + c + k + (2 * c + 1) * (n / k) ≤ 15 * k := by
      have h2c : (2 * c + 1) * (n / k) ≤ 3 * ((n / k) * c) := by
        have h1 : 2 * c + 1 ≤ 3 * c := by omega
        calc
          (2 * c + 1) * (n / k) ≤ (3 * c) * (n / k) := Nat.mul_le_mul_right _ h1
          _ = 3 * ((n / k) * c) := by ring
      omega
    exact (solvableInSpace_pat312_ppm_param hn hk1).mono hbits
  · refine solvableInSpace_of_fintype
      ({ init := (), update := fun _ _ ↦ (), output := fun _ ↦ false } :
        Algorithm Unit (Fin n) Bool) (by simpa using Nat.one_le_pow _ 2 (by decide))
      (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    have hno : ¬ ContainsPattern pat312 τ := fun hpat ↦ by
      have h1 := length_ge_of_containsPattern hpat
      have h2 := hτ'.length_eq
      omega
    rw [mem_ppmProblem_yes]
    simp [Algorithm.run, hno]

/-- By Lemma `p:complement`, `132-PPM_n` is also 1-pass solvable in
$15 \lfloor \sqrt{n \lceil \log_2 n \rceil} \rfloor$ bits for every $n$. -/
theorem solvableInSpace_pat132_ppm (n : ℕ) :
    SolvableInSpace (ppmProblem pat132 n) 1 (15 * Nat.sqrt (n * Nat.clog 2 n)) := by
  rw [← permComplement_pat312]
  exact (solvableInSpace_complement_ppm_iff pat312).mpr (solvableInSpace_pat312_ppm n)

end Papers.arxiv_2507_11291
