module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.DiscreteExamples
public import Papers.arxiv_2503_14117.DiscreteComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zwick's Four-Russians Bound and Counting Complex Sets

This module formalizes Lemmas 9 (`l:zwick`) and 11 (`l:complex_sets`) from Section 2.3
(`ss:basic_results`) of Bruno P. Cavalar and Igor C. Oliveira, *"Boolean Circuit
Complexity and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`).

## Main definitions

* `Papers.arxiv_2503_14117.lowCompSets`: the finset of sets `A ⊆ Γ` with `D(A | B) < s`.

## Main results

* Lemma 9 (`l:zwick`): `zwick_discComp_le` and `zwick_discComp_le_real` — Four-Russians bound
  `D(A | B) ≤ 14 * k * (|B| + k) / Nat.log 2 k` for `1 < D_∩(A | B) = k < ∞`.
* Lemma 11 (`l:complex_sets`): `card_lowCompSets_le` and `exists_high_discComp`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 1. Lemma 9 (`l:zwick`): Four-Russians Bound Relating `D` and `D_∩` -/

/-- Auxiliary elementary bound: `b ^ 2 ≤ 2 * 2 ^ b` for every natural number `b`. -/
private theorem sq_le_two_mul_two_pow (b : ℕ) : b ^ 2 ≤ 2 * 2 ^ b := by
  induction b with
  | zero => decide
  | succ n ih =>
    rcases n with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have hlin : 2 * (k + 3) + 1 ≤ (k + 3) ^ 2 := by nlinarith
      have hpow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
      nlinarith

/-- List of intersection outputs produced by `P`, in chronological order. -/
private def interOutputs {Γ : Type*} [DecidableEq Γ] (P : List (GenStep Γ)) :
    List (Finset Γ) :=
  (P.filter fun s ↦ s.op == .inter).map GenStep.eval

private theorem length_interOutputs {Γ : Type*} [DecidableEq Γ] (P : List (GenStep Γ)) :
    (interOutputs P).length = interCount P := by
  simp only [interOutputs, List.length_map]
  induction P with
  | nil => simp
  | cons s rest ih =>
    cases hop : s.op <;> simp [hop, ih, Nat.add_comm]

/-- A chronological decomposition of a valid step sequence with `k` intersections into
a table `V : Fin (m + k) → Finset Γ` (first `m` entries in `B`, remaining `k` entries
computed as intersections of non-empty unions of strictly earlier entries). -/
private structure InterDecomp (Γ : Type*) [DecidableEq Γ] (m k : ℕ) where
  V : Fin (m + k) → Finset Γ
  lhs : Fin k → Finset (Fin (m + k))
  rhs : Fin k → Finset (Fin (m + k))
  lhs_nonempty : ∀ j, (lhs j).Nonempty
  rhs_nonempty : ∀ j, (rhs j).Nonempty
  lhs_lt : ∀ j, ∀ i ∈ lhs j, i.1 < m + j.1
  rhs_lt : ∀ j, ∀ i ∈ rhs j, i.1 < m + j.1
  val_eq : ∀ j : Fin k,
    V ⟨m + j.1, by omega⟩ = ((lhs j).biUnion V) ∩ ((rhs j).biUnion V)

/-- Extract a chronological `InterDecomp` from any valid sequence `P` starting from `B`. -/
private theorem extract_interDecomp {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (P : List (GenStep Γ)) (hv : ValidSteps B P) :
    ∃ D : InterDecomp Γ B.card (interCount P),
      (∀ i : Fin B.card, D.V ⟨i.1, by omega⟩ ∈ B) ∧
      (∀ X ∈ endPool B P, ∃ S : Finset (Fin (B.card + interCount P)),
        S.Nonempty ∧ X = S.biUnion D.V) := by
  induction P using List.reverseRecOn with
  | nil =>
    have hcnt : interCount ([] : List (GenStep Γ)) = 0 := by simp
    let V : Fin (B.card + interCount ([] : List (GenStep Γ))) → Finset Γ :=
      fun i ↦ B.toList.get ⟨i.1, by rw [Finset.length_toList]; omega⟩
    refine ⟨⟨V, fun j ↦ Fin.elim0 (hcnt ▸ j), fun j ↦ Fin.elim0 (hcnt ▸ j),
        fun j ↦ Fin.elim0 (hcnt ▸ j), fun j ↦ Fin.elim0 (hcnt ▸ j),
        fun j ↦ Fin.elim0 (hcnt ▸ j), fun j ↦ Fin.elim0 (hcnt ▸ j),
        fun j ↦ Fin.elim0 (hcnt ▸ j)⟩, ?_, ?_⟩
    · intro i
      exact Finset.mem_toList.mp (List.get_mem B.toList _)
    · intro X hX
      rw [endPool_nil] at hX
      have hmem : X ∈ B.toList := Finset.mem_toList.mpr hX
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
      have hlen_eq : B.toList.length = B.card := Finset.length_toList B
      let i : Fin (B.card + interCount ([] : List (GenStep Γ))) :=
        ⟨idx.1, by have := idx.2; omega⟩
      refine ⟨{i}, Finset.singleton_nonempty i, ?_⟩
      rw [Finset.singleton_biUnion]
      exact hidx.symm
  | append_singleton P s ih =>
    rw [validSteps_append, validSteps_singleton] at hv
    rcases hv with ⟨hvP, hl, hr⟩
    obtain ⟨D, hbase, hpool⟩ := ih hvP
    obtain ⟨SL, hSLne, hSLeq⟩ := hpool s.lhs hl
    obtain ⟨SR, hSRne, hSReq⟩ := hpool s.rhs hr
    rcases s with ⟨op, sl, sr⟩
    dsimp only at hl hr hSLeq hSReq
    cases op with
    | union =>
      have hcnt : interCount (P ++ [GenStep.mk .union sl sr]) = interCount P := by simp
      let castIdx : Fin (B.card + interCount (P ++ [GenStep.mk .union sl sr])) ≃
          Fin (B.card + interCount P) := finCongr (by omega)
      let castK : Fin (interCount (P ++ [GenStep.mk .union sl sr])) ≃
          Fin (interCount P) := finCongr hcnt
      let D' : InterDecomp Γ B.card (interCount (P ++ [GenStep.mk .union sl sr])) :=
        { V := fun i ↦ D.V (castIdx i)
          lhs := fun j ↦ (D.lhs (castK j)).image castIdx.symm
          rhs := fun j ↦ (D.rhs (castK j)).image castIdx.symm
          lhs_nonempty := fun j ↦ (D.lhs_nonempty (castK j)).image _
          rhs_nonempty := fun j ↦ (D.rhs_nonempty (castK j)).image _
          lhs_lt := fun j i hi ↦ by
            rcases Finset.mem_image.mp hi with ⟨i₀, hi₀, rfl⟩
            simpa [castIdx, castK] using D.lhs_lt (castK j) i₀ hi₀
          rhs_lt := fun j i hi ↦ by
            rcases Finset.mem_image.mp hi with ⟨i₀, hi₀, rfl⟩
            simpa [castIdx, castK] using D.rhs_lt (castK j) i₀ hi₀
          val_eq := fun j ↦ by
            have h1 : ((D.lhs (castK j)).image castIdx.symm).biUnion (fun i ↦ D.V (castIdx i)) =
                (D.lhs (castK j)).biUnion D.V := by
              ext x; simp
            have h2 : ((D.rhs (castK j)).image castIdx.symm).biUnion (fun i ↦ D.V (castIdx i)) =
                (D.rhs (castK j)).biUnion D.V := by
              ext x; simp
            rw [h1, h2]
            exact D.val_eq (castK j) }
      refine ⟨D', fun i ↦ hbase i, fun X hX ↦ ?_⟩
      rw [endPool_append, endPool_cons, endPool_nil] at hX
      rcases Finset.mem_insert.mp hX with rfl | hXP
      · refine ⟨(SL ∪ SR).image castIdx.symm, (hSLne.mono Finset.subset_union_left).image _, ?_⟩
        rw [GenStep.eval_union]
        ext x
        rw [Finset.mem_union]
        have hxL : x ∈ sl ↔ x ∈ SL.biUnion D.V := by rw [hSLeq]
        have hxR : x ∈ sr ↔ x ∈ SR.biUnion D.V := by rw [hSReq]
        rw [hxL, hxR]
        simp only [D', Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro (⟨a, ha, hxa⟩ | ⟨a, ha, hxa⟩)
          · exact ⟨castIdx.symm a, ⟨a, Finset.mem_union_left _ ha, rfl⟩, by simpa using hxa⟩
          · exact ⟨castIdx.symm a, ⟨a, Finset.mem_union_right _ ha, rfl⟩, by simpa using hxa⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
          rcases Finset.mem_union.mp ha with ha | ha
          · exact Or.inl ⟨a, ha, by simpa using hxa⟩
          · exact Or.inr ⟨a, ha, by simpa using hxa⟩
      · obtain ⟨SX, hSXne, hSXeq⟩ := hpool X hXP
        refine ⟨SX.image castIdx.symm, hSXne.image _, ?_⟩
        rw [hSXeq]
        ext x
        simp only [D', Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun ⟨a, ha, hxa⟩ ↦ ⟨castIdx.symm a, ⟨a, ha, rfl⟩, by simpa using hxa⟩,
          fun ⟨_, ⟨a, ha, rfl⟩, hxa⟩ ↦ ⟨a, ha, by simpa using hxa⟩⟩
    | inter =>
      have hcnt : interCount (P ++ [GenStep.mk .inter sl sr]) = interCount P + 1 := by simp
      let k := interCount P
      let m := B.card
      let emb : Fin (m + k) → Fin (m + interCount (P ++ [GenStep.mk .inter sl sr])) :=
        fun i ↦ ⟨i.1, by omega⟩
      let V' : Fin (m + interCount (P ++ [GenStep.mk .inter sl sr])) → Finset Γ :=
        fun i ↦ if h : i.1 < m + k then D.V ⟨i.1, h⟩ else sl ∩ sr
      have hV'emb : ∀ i : Fin (m + k), V' (emb i) = D.V i := fun i ↦ by
        simp [V', emb, i.2]
      let D' : InterDecomp Γ m (interCount (P ++ [GenStep.mk .inter sl sr])) :=
        { V := V'
          lhs := fun j ↦ if hj : j.1 < k then (D.lhs ⟨j.1, hj⟩).image emb else SL.image emb
          rhs := fun j ↦ if hj : j.1 < k then (D.rhs ⟨j.1, hj⟩).image emb else SR.image emb
          lhs_nonempty := fun j ↦ by
            split_ifs with hj
            · exact (D.lhs_nonempty ⟨j.1, hj⟩).image emb
            · exact hSLne.image emb
          rhs_nonempty := fun j ↦ by
            split_ifs with hj
            · exact (D.rhs_nonempty ⟨j.1, hj⟩).image emb
            · exact hSRne.image emb
          lhs_lt := fun j i hi ↦ by
            split_ifs at hi with hj
            · rcases Finset.mem_image.mp hi with ⟨i₀, hi₀, rfl⟩
              exact D.lhs_lt ⟨j.1, hj⟩ i₀ hi₀
            · rcases Finset.mem_image.mp hi with ⟨i₀, _, rfl⟩
              have hj_eq : j.1 = k := by omega
              dsimp [emb]; omega
          rhs_lt := fun j i hi ↦ by
            split_ifs at hi with hj
            · rcases Finset.mem_image.mp hi with ⟨i₀, hi₀, rfl⟩
              exact D.rhs_lt ⟨j.1, hj⟩ i₀ hi₀
            · rcases Finset.mem_image.mp hi with ⟨i₀, _, rfl⟩
              have hj_eq : j.1 = k := by omega
              dsimp [emb]; omega
          val_eq := fun j ↦ by
            by_cases hj : j.1 < k
            · have hlt : m + j.1 < m + k := by omega
              have h1 : (if hj' : j.1 < k then (D.lhs ⟨j.1, hj'⟩).image emb
                  else SL.image emb).biUnion V' = (D.lhs ⟨j.1, hj⟩).biUnion D.V := by
                ext x; simp [hj, hV'emb]; rfl
              have h2 : (if hj' : j.1 < k then (D.rhs ⟨j.1, hj'⟩).image emb
                  else SR.image emb).biUnion V' = (D.rhs ⟨j.1, hj⟩).biUnion D.V := by
                ext x; simp [hj, hV'emb]; rfl
              rw [h1, h2]
              simpa [V', hlt] using D.val_eq ⟨j.1, hj⟩
            · have hnlt : ¬ (m + j.1 < m + k) := by omega
              have h1 : (if hj' : j.1 < k then (D.lhs ⟨j.1, hj'⟩).image emb
                  else SL.image emb).biUnion V' = SL.biUnion D.V := by
                ext x; simp [hj, hV'emb]; rfl
              have h2 : (if hj' : j.1 < k then (D.rhs ⟨j.1, hj'⟩).image emb
                  else SR.image emb).biUnion V' = SR.biUnion D.V := by
                ext x; simp [hj, hV'emb]; rfl
              rw [h1, h2]
              simp [V', hnlt, ← hSLeq, ← hSReq] }
      refine ⟨D', fun i ↦ ?_, fun X hX ↦ ?_⟩
      · have hlt : i.1 < m + k := by omega
        simpa [D', V', hlt] using hbase i
      · rw [endPool_append, endPool_cons, endPool_nil] at hX
        rcases Finset.mem_insert.mp hX with rfl | hXP
        · let lastIdx : Fin (m + interCount (P ++ [GenStep.mk .inter sl sr])) :=
            ⟨m + k, by omega⟩
          refine ⟨{lastIdx}, Finset.singleton_nonempty lastIdx, ?_⟩
          simp [D', V', lastIdx]
        · obtain ⟨SX, hSXne, hSXeq⟩ := hpool X hXP
          refine ⟨SX.image emb, hSXne.image emb, ?_⟩
          rw [hSXeq]
          ext x
          simp only [D', Finset.mem_biUnion, Finset.mem_image]
          exact ⟨fun ⟨a, ha, hxa⟩ ↦ ⟨emb a, ⟨a, ha, rfl⟩, by rwa [hV'emb]⟩,
            fun ⟨_, ⟨a, ha, rfl⟩, hxa⟩ ↦ ⟨a, ha, by rwa [hV'emb] at hxa⟩⟩

/-- Precompute all non-empty subset unions of a single block `f : Fin b → Finset Γ`
already in `avail` using at most `2 ^ b` union steps. -/
private theorem precompute_block_unions {Γ : Type*} [DecidableEq Γ] {b : ℕ}
    (avail : Finset (Finset Γ)) (f : Fin b → Finset Γ) (hf : ∀ r : Fin b, f r ∈ avail) :
    ∃ Q : List (GenStep Γ),
      ValidSteps avail Q ∧
      Q.length ≤ 2 ^ b ∧
      ∀ T : Finset (Fin b), T.Nonempty → T.biUnion f ∈ endPool avail Q := by
  have hbuild : ∀ s : ℕ, ∃ Q : List (GenStep Γ),
      ValidSteps avail Q ∧
      Q.length ≤ ((Finset.univ : Finset (Finset (Fin b))).filter
        fun T ↦ T.Nonempty ∧ T.card ≤ s).card ∧
      ∀ T : Finset (Fin b), T.Nonempty → T.card ≤ s → T.biUnion f ∈ endPool avail Q := by
    intro s
    induction s with
    | zero =>
      refine ⟨[], by simp, Nat.zero_le _, fun T hne hle ↦ ?_⟩
      have : T.card = 0 := Nat.eq_zero_of_le_zero hle
      exact absurd (Finset.card_eq_zero.mp this) hne.ne_empty
    | succ s ih =>
      obtain ⟨Q₀, hv₀, hlen₀, hmem₀⟩ := ih
      let layer : Finset (Finset (Fin b)) :=
        Finset.univ.filter fun T ↦ T.Nonempty ∧ T.card = s + 1
      have hadd : ∀ L : List (Finset (Fin b)), (∀ T ∈ L, T ∈ layer) →
          ∃ Q₁ : List (GenStep Γ),
            ValidSteps (endPool avail Q₀) Q₁ ∧
            Q₁.length ≤ L.length ∧
            ∀ T ∈ L, T.biUnion f ∈ endPool (endPool avail Q₀) Q₁ := by
        intro L hL
        induction L with
        | nil => exact ⟨[], by simp, le_refl 0, fun _ h ↦ absurd h List.not_mem_nil⟩
        | cons T tl ihL =>
          obtain ⟨Qa, hva, hlena, hmema⟩ := ihL (fun U hU ↦ hL U (List.mem_cons_of_mem T hU))
          have hT : T ∈ layer := hL T List.mem_cons_self
          rcases (Finset.mem_filter.mp hT).2 with ⟨hTne, hTcard⟩
          obtain ⟨r, hr⟩ := hTne
          by_cases hs0 : s = 0
          · have hT1 : T.card = 1 := by omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hT1
            have hsing : T = {r} := by
              rw [hy] at hr
              rw [hy, Finset.mem_singleton.mp hr]
            refine ⟨Qa, hva, by rw [List.length_cons]; omega, fun U hU ↦ ?_⟩
            rcases List.mem_cons.mp hU with rfl | hUtl
            · rw [hsing, Finset.singleton_biUnion]
              exact subset_endPool _ Qa (subset_endPool avail Q₀ (hf r))
            · exact hmema U hUtl
          · let T' : Finset (Fin b) := T.erase r
            have hT'card : T'.card = s := by
              rw [Finset.card_erase_of_mem hr, hTcard]; omega
            have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
            have hT'mem : T'.biUnion f ∈ endPool (endPool avail Q₀) Qa :=
              subset_endPool _ Qa (hmem₀ T' hT'ne (by omega))
            have hrmem : f r ∈ endPool (endPool avail Q₀) Qa :=
              subset_endPool _ Qa (subset_endPool avail Q₀ (hf r))
            let st : GenStep Γ := ⟨.union, f r, T'.biUnion f⟩
            have hsteval : st.eval = T.biUnion f := by
              rw [GenStep.eval_union]
              have hT_eq : insert r T' = T := Finset.insert_erase hr
              rw [← hT_eq, Finset.biUnion_insert]
            refine ⟨Qa ++ [st], (validSteps_append _ Qa [st]).mpr
              ⟨hva, (validSteps_singleton _ st).mpr ⟨hrmem, hT'mem⟩⟩, by simp; omega, fun U hU ↦ ?_⟩
            rw [endPool_append]
            rcases List.mem_cons.mp hU with rfl | hUtl
            · rw [endPool_cons, endPool_nil, hsteval]; exact Finset.mem_insert_self _ _
            · exact subset_endPool _ [st] (hmema U hUtl)
      obtain ⟨Q₁, hv₁, hlen₁, hmem₁⟩ := hadd layer.toList (fun T hT ↦ Finset.mem_toList.mp hT)
      refine ⟨Q₀ ++ Q₁, (validSteps_append avail Q₀ Q₁).mpr ⟨hv₀, hv₁⟩, ?_, ?_⟩
      · have hdisj : Disjoint
            ((Finset.univ : Finset (Finset (Fin b))).filter fun T ↦ T.Nonempty ∧ T.card ≤ s)
            layer := by
          rw [Finset.disjoint_left]
          intro T h1 h2
          have c1 := (Finset.mem_filter.mp h1).2.2
          have c2 := (Finset.mem_filter.mp h2).2.2
          omega
        have hunion :
            ((Finset.univ : Finset (Finset (Fin b))).filter fun T ↦ T.Nonempty ∧ T.card ≤ s) ∪
              layer =
            (Finset.univ : Finset (Finset (Fin b))).filter
              fun T ↦ T.Nonempty ∧ T.card ≤ s + 1 := by
          ext T
          simp only [layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            by_cases hle : T.card ≤ s
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨h1, by omega⟩
        rw [List.length_append, ← hunion, Finset.card_union_of_disjoint hdisj]
        rw [Finset.length_toList] at hlen₁
        omega
      · intro T hTne hTle
        rw [endPool_append]
        by_cases hle : T.card ≤ s
        · exact subset_endPool _ Q₁ (hmem₀ T hTne hle)
        · exact hmem₁ T (Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne, by omega⟩))
  obtain ⟨Q, hv, hlen, hmem⟩ := hbuild b
  refine ⟨Q, hv, ?_, fun T hTne ↦ hmem T hTne (by simpa using Finset.card_le_univ T)⟩
  calc
    Q.length ≤ ((Finset.univ : Finset (Finset (Fin b))).filter
        fun T ↦ T.Nonempty ∧ T.card ≤ b).card := hlen
    _ ≤ (Finset.univ : Finset (Finset (Fin b))).card := Finset.card_le_univ _
    _ = 2 ^ b := by simp

/-- Evaluate a non-empty subset union `S.biUnion V` (`∀ i ∈ S, i.1 < t`) using precomputed
blocks `q < t / b` and individual tail entries `(t / b) * b ≤ i < t` in at most
`t / b + b` union steps. -/
private theorem eval_subset_via_blocks {Γ : Type*} [DecidableEq Γ] {N b : ℕ}
    (hb : 1 ≤ b) (V : Fin N → Finset Γ) (t : ℕ) (ht : t ≤ N)
    (avail : Finset (Finset Γ))
    (hsingle : ∀ i : Fin N, i.1 < t → V i ∈ avail)
    (hblock : ∀ (q : ℕ) (hq : (q + 1) * b ≤ t) (T : Finset (Fin b)), T.Nonempty →
      (T.biUnion fun r ↦ V ⟨q * b + r.1, by have := r.2; nlinarith⟩) ∈ avail)
    (S : Finset (Fin N)) (hSne : S.Nonempty) (hSlt : ∀ i ∈ S, i.1 < t) :
    ∃ Q : List (GenStep Γ),
      ValidSteps avail Q ∧
      S.biUnion V ∈ endPool avail Q ∧
      Q.length ≤ t / b + b := by
  let numBlocks := t / b
  let blockPiece : (q : Fin numBlocks) → Finset (Fin b) := fun q ↦
    Finset.univ.filter fun r : Fin b ↦
      (⟨q.1 * b + r.1, by
        have hq : (q.1 + 1) * b ≤ t := by
          have h1 : q.1 + 1 ≤ t / b := q.2
          calc (q.1 + 1) * b ≤ (t / b) * b := Nat.mul_le_mul_right b h1
            _ ≤ t := Nat.div_mul_le_self t b
        have := r.2; nlinarith⟩ : Fin N) ∈ S
  let activeBlocks : Finset (Fin numBlocks) :=
    Finset.univ.filter fun q ↦ (blockPiece q).Nonempty
  let tailIdx : Finset (Fin N) := S.filter fun i ↦ numBlocks * b ≤ i.1
  let blockSets : List (Finset Γ) :=
    activeBlocks.toList.map fun q ↦
      (blockPiece q).biUnion fun r ↦
        V ⟨q.1 * b + r.1, by
          have hq : (q.1 + 1) * b ≤ t := by
            have h1 : q.1 + 1 ≤ t / b := q.2
            calc (q.1 + 1) * b ≤ (t / b) * b := Nat.mul_le_mul_right b h1
              _ ≤ t := Nat.div_mul_le_self t b
          have := r.2; nlinarith⟩
  let tailSets : List (Finset Γ) := tailIdx.toList.map V
  let pieces : List (Finset Γ) := blockSets ++ tailSets
  have hpieces_ne : pieces ≠ [] := by
    obtain ⟨i, hi⟩ := hSne
    have hilt := hSlt i hi
    by_cases htail : numBlocks * b ≤ i.1
    · have hi_tail : i ∈ tailIdx := Finset.mem_filter.mpr ⟨hi, htail⟩
      have hmem_t : V i ∈ tailSets := List.mem_map_of_mem (Finset.mem_toList.mpr hi_tail)
      intro hnil
      have hmem_p : V i ∈ pieces := List.mem_append_right blockSets hmem_t
      rw [hnil] at hmem_p; cases hmem_p
    · have hqlt : i.1 / b < numBlocks := by
        dsimp only [numBlocks] at htail ⊢
        have h1 : i.1 / b * b ≤ i.1 := Nat.div_mul_le_self i.1 b
        by_contra hge
        have h2 : t / b ≤ i.1 / b := Nat.le_of_not_lt hge
        have h3 : (t / b) * b ≤ (i.1 / b) * b := Nat.mul_le_mul_right b h2
        omega
      let q : Fin numBlocks := ⟨i.1 / b, hqlt⟩
      let r : Fin b := ⟨i.1 % b, Nat.mod_lt i.1 hb⟩
      have hqr : q.1 * b + r.1 = i.1 := by
        dsimp [q, r]
        have := Nat.div_add_mod i.1 b
        linarith [Nat.mul_comm (i.1 / b) b]
      have hr_mem : r ∈ blockPiece q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
        convert hi using 1
        exact Fin.ext hqr
      have hq_act : q ∈ activeBlocks := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨r, hr_mem⟩⟩
      have hmem_bs : _ ∈ blockSets := List.mem_map_of_mem (Finset.mem_toList.mpr hq_act)
      intro hnil
      have hmem_p : _ ∈ pieces := List.mem_append_left tailSets hmem_bs
      rw [hnil] at hmem_p; cases hmem_p
  have hpieces_avail : ∀ X ∈ pieces, X ∈ avail := by
    intro X hX
    rcases List.mem_append.mp hX with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
      have hqne : (blockPiece q).Nonempty := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
      have hqle : (q.1 + 1) * b ≤ t := by
        have h1 : q.1 + 1 ≤ t / b := q.2
        calc (q.1 + 1) * b ≤ (t / b) * b := Nat.mul_le_mul_right b h1
          _ ≤ t := Nat.div_mul_le_self t b
      exact hblock q.1 hqle (blockPiece q) hqne
    · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
      exact hsingle i (hSlt i (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1)
  obtain ⟨hv, hmem, _, hlen, hex⟩ := foldUnionSteps_spec avail pieces hpieces_ne hpieces_avail
  have heq : (foldUnionSteps pieces hpieces_ne).2 = S.biUnion V := by
    ext x
    rw [hex, Finset.mem_biUnion]
    constructor
    · rintro ⟨X, hXp, hxX⟩
      rcases List.mem_append.mp hXp with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, _, rfl⟩
        rcases Finset.mem_biUnion.mp hxX with ⟨r, hr, hxr⟩
        exact ⟨_, (Finset.mem_filter.mp hr).2, hxr⟩
      · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
        exact ⟨i, (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1, hxX⟩
    · rintro ⟨i, hiS, hxi⟩
      have hilt := hSlt i hiS
      by_cases htail : numBlocks * b ≤ i.1
      · refine ⟨V i, List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiS, htail⟩))), hxi⟩
      · have hqlt : i.1 / b < numBlocks := by
          dsimp only [numBlocks] at htail ⊢
          have h1 : (i.1 / b) * b ≤ i.1 := Nat.div_mul_le_self i.1 b
          by_contra hge
          have h2 : t / b ≤ i.1 / b := Nat.le_of_not_lt hge
          have h3 : (t / b) * b ≤ (i.1 / b) * b := Nat.mul_le_mul_right b h2
          omega
        let q : Fin numBlocks := ⟨i.1 / b, hqlt⟩
        let r : Fin b := ⟨i.1 % b, Nat.mod_lt i.1 hb⟩
        have hqr : q.1 * b + r.1 = i.1 := by
          dsimp [q, r]
          have := Nat.div_add_mod i.1 b
          linarith [Nat.mul_comm (i.1 / b) b]
        have hr_mem : r ∈ blockPiece q := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          convert hiS using 1
          exact Fin.ext hqr
        have hq_act : q ∈ activeBlocks := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨r, hr_mem⟩⟩
        refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hq_act)),
          Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩⟩
        convert hxi using 2
        exact Fin.ext hqr
  rw [heq] at hmem
  have htail_card : tailIdx.card ≤ b := by
    have hinj : ∀ i ∈ tailIdx, i.1 - numBlocks * b < b := by
      intro i hi
      have hilt := hSlt i (Finset.mem_filter.mp hi).1
      have hge := (Finset.mem_filter.mp hi).2
      have hmod : numBlocks * b + t % b = t := by
        dsimp [numBlocks]; linarith [Nat.div_add_mod t b, Nat.mul_comm (t / b) b]
      have hrem : t % b < b := Nat.mod_lt t hb
      omega
    have hcard_le : tailIdx.card ≤ (Finset.range b).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ i.1 - numBlocks * b)
        (fun i hi ↦ Finset.mem_range.mpr (hinj i hi)) ?_
      intro i hi j hj hij
      dsimp only at hij
      have hi1 := (Finset.mem_filter.mp hi).2
      have hj1 := (Finset.mem_filter.mp hj).2
      exact Fin.ext (by omega)
    simpa using hcard_le
  have hact_card : activeBlocks.card ≤ numBlocks := by
    simpa using Finset.card_le_univ activeBlocks
  refine ⟨(foldUnionSteps pieces hpieces_ne).1, hv, hmem, ?_⟩
  have hplen : pieces.length = activeBlocks.card + tailIdx.card := by
    simp [pieces, blockSets, tailSets, List.length_append, List.length_map, Finset.length_toList]
  omega

/-- Precompute all blocks `q < qMax` from an initial pool containing all `V i` (`i < qMax * b`). -/
private theorem precompute_prefix_blocks {Γ : Type*} [DecidableEq Γ] {N b : ℕ}
    (V : Fin N → Finset Γ) (qMax : ℕ) (hqMax : qMax * b ≤ N)
    (avail : Finset (Finset Γ))
    (hsingle : ∀ i : Fin N, i.1 < qMax * b → V i ∈ avail) :
    ∃ Q : List (GenStep Γ),
      ValidSteps avail Q ∧
      Q.length ≤ qMax * 2 ^ b ∧
      ∀ (q : ℕ) (hq : q < qMax) (T : Finset (Fin b)), T.Nonempty →
        (T.biUnion fun r ↦ V ⟨q * b + r.1, by have := r.2; nlinarith⟩) ∈ endPool avail Q := by
  induction qMax with
  | zero => exact ⟨[], by simp, by simp, fun _ hq _ _ ↦ absurd hq (Nat.not_lt_zero _)⟩
  | succ q ih =>
    have hq_le : q * b ≤ N := by nlinarith
    obtain ⟨Q₁, hv₁, hlen₁, hmem₁⟩ := ih hq_le (fun i hi ↦ hsingle i (by nlinarith))
    let f : Fin b → Finset Γ := fun r ↦ V ⟨q * b + r.1, by have := r.2; nlinarith⟩
    have hf : ∀ r : Fin b, f r ∈ endPool avail Q₁ := fun r ↦
      subset_endPool avail Q₁ (hsingle _ (by have := r.2; nlinarith))
    obtain ⟨Q₂, hv₂, hlen₂, hmem₂⟩ := precompute_block_unions (endPool avail Q₁) f hf
    refine ⟨Q₁ ++ Q₂, (validSteps_append avail Q₁ Q₂).mpr ⟨hv₁, hv₂⟩, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · intro q' hq' T hTne
      rw [endPool_append]
      by_cases hlt : q' < q
      · exact subset_endPool _ Q₂ (hmem₁ q' hlt T hTne)
      · have hqeq : q' = q := by omega
        subst hqeq
        exact hmem₂ T hTne

/-- **Lemma 9 (`l:zwick`, Zwick 1996 / Four Russians, explicit integer form)**:
if `1 < D_∩(A | B) = k < ∞`, then `D(A | B) ≤ 14 * k * (|B| + k) / Nat.log 2 k`. -/
theorem zwick_discComp_le {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {k : ℕ}
    (hk : 1 < k) (hinter : interComp A B = (k : ℕ∞)) :
    discComp A B ≤ ((14 * k * (B.card + k) / Nat.log 2 k : ℕ) : ℕ∞) := by
  have hreach : ReachableFrom A B :=
    interComp_ne_top_iff.mp (by rw [hinter]; exact ENat.natCast_ne_top k)
  obtain ⟨P, hP, hPcnt⟩ := exists_generatesFrom_interCount_eq_interComp hreach
  have hcnt : interCount P = k := by
    have : (interCount P : ℕ∞) = (k : ℕ∞) := hPcnt.trans hinter
    exact_mod_cast this
  obtain ⟨D, hbase, hpool⟩ := extract_interDecomp B P hP.validSteps
  obtain ⟨Sout, hSout_ne, hSout_eq⟩ := hpool A (mem_endPool_of_generatesFrom hP)
  let m := B.card
  let b := Nat.log 2 k
  have hb : 1 ≤ b := Nat.log_pos (by decide) hk
  have h2b_le : 2 ^ b ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hb2_le : b ^ 2 ≤ 2 * k := (sq_le_two_mul_two_pow b).trans (by omega)
  have hN : m + interCount P = m + k := by omega
  -- Inductively build `V` for prefixes `t = m + r` (`0 ≤ r ≤ interCount P`).
  have hsim : ∀ (r : ℕ) (hr : r ≤ interCount P),
      ∃ Q : List (GenStep Γ),
        ValidSteps B Q ∧
        Q.length ≤ ((m + r) / b) * 2 ^ b + r * (2 * ((m + k) / b + b) + 1) ∧
        (∀ i : Fin (m + interCount P), i.1 < m + r → D.V i ∈ endPool B Q) ∧
        (∀ (q : ℕ) (hq : (q + 1) * b ≤ m + r) (T : Finset (Fin b)), T.Nonempty →
          (T.biUnion fun s ↦ D.V ⟨q * b + s.1, by have := s.2; nlinarith⟩) ∈ endPool B Q) := by
    intro r hr
    induction r with
    | zero =>
      have hqMax : (m / b) * b ≤ m + interCount P := by
        have := Nat.div_mul_le_self m b; omega
      obtain ⟨Q₀, hv₀, hlen₀, hblk₀⟩ := precompute_prefix_blocks D.V (m / b) hqMax B
        (fun i hi ↦ by
          have him : i.1 < m := by have := Nat.div_mul_le_self m b; omega
          exact hbase ⟨i.1, him⟩)
      refine ⟨Q₀, hv₀, by simpa using hlen₀, ?_, ?_⟩
      · intro i hi
        exact subset_endPool B Q₀ (hbase ⟨i.1, by omega⟩)
      · intro q hq T hTne
        have hqlt : q < m / b := by
          have : q + 1 ≤ m / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
          omega
        exact hblk₀ q hqlt T hTne
    | succ r ih =>
      obtain ⟨Q₁, hv₁, hlen₁, hsing₁, hblk₁⟩ := ih (by omega)
      let j : Fin (interCount P) := ⟨r, hr⟩
      have ht_le : m + r ≤ m + interCount P := by omega
      obtain ⟨QL, hvL, hmemL, hlenL⟩ := eval_subset_via_blocks hb D.V (m + r) ht_le
        (endPool B Q₁) hsing₁ hblk₁ (D.lhs j) (D.lhs_nonempty j) (D.lhs_lt j)
      have hsingL : ∀ i : Fin (m + interCount P), i.1 < m + r →
          D.V i ∈ endPool (endPool B Q₁) QL :=
        fun i hi ↦ subset_endPool _ QL (hsing₁ i hi)
      have hblkL : ∀ (q : ℕ) (hq : (q + 1) * b ≤ m + r) (T : Finset (Fin b)), T.Nonempty →
          (T.biUnion fun s ↦ D.V ⟨q * b + s.1, by have := s.2; nlinarith⟩) ∈
            endPool (endPool B Q₁) QL :=
        fun q hq T hTne ↦ subset_endPool _ QL (hblk₁ q hq T hTne)
      obtain ⟨QR, hvR, hmemR, hlenR⟩ := eval_subset_via_blocks hb D.V (m + r) ht_le
        (endPool (endPool B Q₁) QL) hsingL hblkL (D.rhs j) (D.rhs_nonempty j) (D.rhs_lt j)
      let st : GenStep Γ := ⟨.inter, (D.lhs j).biUnion D.V, (D.rhs j).biUnion D.V⟩
      have hst_eval : st.eval = D.V ⟨m + r, by omega⟩ := by
        dsimp only [st]
        rw [GenStep.eval_inter]
        exact (D.val_eq j).symm
      let Q₂ := Q₁ ++ QL ++ QR ++ [st]
      have hv₂ : ValidSteps B Q₂ := by
        simp only [Q₂, validSteps_append, validSteps_singleton, endPool_append]
        exact ⟨⟨⟨hv₁, hvL⟩, hvR⟩, subset_endPool _ QR hmemL, hmemR⟩
      have hsing₂ : ∀ i : Fin (m + interCount P), i.1 < m + (r + 1) → D.V i ∈ endPool B Q₂ := by
        intro i hi
        simp only [Q₂, endPool_append, endPool_cons, endPool_nil]
        by_cases hlt : i.1 < m + r
        · exact Finset.mem_insert_of_mem (subset_endPool _ QR (subset_endPool _ QL (hsing₁ i hlt)))
        · have heqi : i = ⟨m + r, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heqi, ← hst_eval]
          exact Finset.mem_insert_self _ _
      have hdiv_step : (m + r + 1) / b = (m + r) / b ∨ (m + r + 1) / b = (m + r) / b + 1 := by
        have h1 : (m + r) / b ≤ (m + r + 1) / b := Nat.div_le_div_right (by omega)
        have h2 : (m + r + 1) / b ≤ (m + r) / b + 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hb]
          have hdiv := Nat.div_add_mod (m + r) b
          have hmod := Nat.mod_lt (m + r) hb
          nlinarith [Nat.mul_comm ((m + r) / b) b]
        omega
      rcases hdiv_step with hsame | hinc
      · refine ⟨Q₂, hv₂, ?_, hsing₂, ?_⟩
        · have hdiv_le : (m + r) / b ≤ (m + k) / b := Nat.div_le_div_right (by omega)
          simp only [Q₂, List.length_append, List.length_cons, List.length_nil]
          rw [show m + (r + 1) = m + r + 1 by omega, hsame]
          nlinarith
        · intro q hq T hTne
          have hq_old : (q + 1) * b ≤ m + r := by
            have hle1 : q + 1 ≤ (m + r + 1) / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
            rw [hsame] at hle1
            calc (q + 1) * b ≤ ((m + r) / b) * b := Nat.mul_le_mul_right b hle1
              _ ≤ m + r := Nat.div_mul_le_self (m + r) b
          simp only [Q₂, endPool_append, endPool_cons, endPool_nil]
          exact Finset.mem_insert_of_mem
            (subset_endPool _ QR (subset_endPool _ QL (hblk₁ q hq_old T hTne)))
      · let qNew := (m + r) / b
        have hqNew_bound : (qNew + 1) * b ≤ m + (r + 1) := by
          have : qNew + 1 = (m + r + 1) / b := hinc.symm
          rw [this]
          exact Nat.div_mul_le_self (m + r + 1) b
        let f : Fin b → Finset Γ := fun s ↦ D.V ⟨qNew * b + s.1, by have := s.2; nlinarith⟩
        have hf : ∀ s : Fin b, f s ∈ endPool B Q₂ := fun s ↦
          hsing₂ _ (by have := s.2; nlinarith)
        obtain ⟨Qblk, hvblk, hlenblk, hmemblk⟩ := precompute_block_unions (endPool B Q₂) f hf
        refine ⟨Q₂ ++ Qblk, (validSteps_append B Q₂ Qblk).mpr ⟨hv₂, hvblk⟩, ?_, ?_, ?_⟩
        · have hdiv_le : (m + r) / b ≤ (m + k) / b := Nat.div_le_div_right (by omega)
          simp only [Q₂, List.length_append, List.length_cons, List.length_nil]
          rw [show m + (r + 1) = m + r + 1 by omega, hinc]
          nlinarith
        · intro i hi
          rw [endPool_append]
          exact subset_endPool _ Qblk (hsing₂ i hi)
        · intro q hq T hTne
          rw [endPool_append]
          by_cases hlt : q < qNew
          · have hq_old : (q + 1) * b ≤ m + r := by
              have : q + 1 ≤ (m + r) / b := hlt
              calc (q + 1) * b ≤ ((m + r) / b) * b := Nat.mul_le_mul_right b this
                _ ≤ m + r := Nat.div_mul_le_self (m + r) b
            exact subset_endPool _ Qblk (by
              simp only [Q₂, endPool_append, endPool_cons, endPool_nil]
              exact Finset.mem_insert_of_mem
                (subset_endPool _ QR (subset_endPool _ QL (hblk₁ q hq_old T hTne))))
          · have hqle : q + 1 ≤ qNew + 1 := by
              have : q + 1 ≤ (m + r + 1) / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
              omega
            have hqeq : q = qNew := by omega
            subst hqeq
            exact hmemblk T hTne
  obtain ⟨Qmain, hvmain, hlenmain, hsingmain, hblkmain⟩ := hsim (interCount P) (le_refl _)
  obtain ⟨Qout, hvout, hmemout, hlenout⟩ := eval_subset_via_blocks hb D.V (m + interCount P)
    (le_refl _) (endPool B Qmain) hsingmain hblkmain Sout hSout_ne (fun i _ ↦ i.2)
  rw [← hSout_eq] at hmemout
  let finalStep : GenStep Γ := ⟨.union, A, A⟩
  have hgen := generatesFrom_of_mem_endPool ((validSteps_append B Qmain Qout).mpr ⟨hvmain, hvout⟩)
    (by simpa [endPool_append] using hmemout)
  have hle_disc := discComp_le hgen
  have hlen_total : (Qmain ++ Qout ++ [finalStep]).length ≤ 14 * k * (m + k) / b := by
    rw [Nat.le_div_iff_mul_le hb]
    have hmul_div : ((m + k) / b) * b ≤ m + k := Nat.div_mul_le_self (m + k) b
    have hlen_sum : (Qmain ++ Qout ++ [finalStep]).length ≤
        ((m + k) / b) * 2 ^ b + (2 * k + 1) * ((m + k) / b) + (2 * k + 1) * b + k + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hcnt] at hlenmain hlenout
      nlinarith
    have hmul1 : (((m + k) / b) * 2 ^ b + (2 * k + 1) * ((m + k) / b)) * b ≤
        4 * k * (m + k) := by
      have : (((m + k) / b) * 2 ^ b + (2 * k + 1) * ((m + k) / b)) * b =
          (((m + k) / b) * b) * (2 ^ b + (2 * k + 1)) := by ring
      rw [this]
      calc (((m + k) / b) * b) * (2 ^ b + (2 * k + 1))
          ≤ (m + k) * (4 * k) := Nat.mul_le_mul hmul_div (by omega)
        _ = 4 * k * (m + k) := by ring
    have hmul2 : ((2 * k + 1) * b + k + 1) * b ≤ 10 * k * (m + k) := by
      have hblt : b ≤ b ^ 2 := by nlinarith
      nlinarith
    calc (Qmain ++ Qout ++ [finalStep]).length * b
        ≤ (((m + k) / b) * 2 ^ b + (2 * k + 1) * ((m + k) / b) +
            (2 * k + 1) * b + k + 1) * b := Nat.mul_le_mul_right b hlen_sum
      _ = (((m + k) / b) * 2 ^ b + (2 * k + 1) * ((m + k) / b)) * b +
            ((2 * k + 1) * b + k + 1) * b := by ring
      _ ≤ 4 * k * (m + k) + 10 * k * (m + k) := Nat.add_le_add hmul1 hmul2
      _ = 14 * k * (m + k) := by ring
  exact hle_disc.trans (by exact_mod_cast hlen_total)

/-- **Lemma 9 (`l:zwick`, real-logarithm form)**:
for `1 < D_∩(A | B) = k < ∞`,
`(D(A | B) : ℝ) ≤ (28 / Real.log 2) * (k * (|B| + k) / Real.log k)`. -/
theorem zwick_discComp_le_real {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {k : ℕ}
    (hk : 1 < k) (hinter : interComp A B = (k : ℕ∞)) :
    (discComp A B).toNat ≤ 14 * k * (B.card + k) / Nat.log 2 k ∧
    ((discComp A B).toNat : ℝ) ≤
      (28 / Real.log 2) * ((k : ℝ) * ((B.card : ℝ) + (k : ℝ)) / Real.log (k : ℝ)) := by
  have hle_enat := zwick_discComp_le hk hinter
  have htoNat : (discComp A B).toNat ≤ 14 * k * (B.card + k) / Nat.log 2 k := by
    have hfin : discComp A B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_enat
    have hcoe : ((discComp A B).toNat : ℕ∞) = discComp A B := ENat.natCast_toNat hfin
    rw [← hcoe] at hle_enat
    exact_mod_cast hle_enat
  refine ⟨htoNat, ?_⟩
  let b := Nat.log 2 k
  have hb : 1 ≤ b := Nat.log_pos (by decide) hk
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogk_pos : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (b + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) k
  have hlogk_lt : Real.log (k : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) (le_of_lt hk_lt_pow)
    simpa [Real.log_pow] using h1
  have hb1_le : ((b + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
    push_cast; linarith [(by exact_mod_cast hb : (1 : ℝ) ≤ (b : ℝ))]
  have hlogk_le_2b : Real.log (k : ℝ) ≤ 2 * (b : ℝ) * Real.log 2 := by
    nlinarith
  have hdiv_le : ((14 * k * (B.card + k) / b : ℕ) : ℝ) ≤
      (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ))) / (b : ℝ) := by
    rw [le_div_iff₀ hb_pos]
    have hnat : (14 * k * (B.card + k) / b) * b ≤ 14 * k * (B.card + k) :=
      Nat.div_mul_le_self _ b
    exact_mod_cast hnat
  have hinv : (1 : ℝ) / (b : ℝ) ≤ (2 * Real.log 2) / Real.log (k : ℝ) := by
    rw [div_le_div_iff₀ hb_pos hlogk_pos]
    linarith
  have hnum_nn : (0 : ℝ) ≤ 14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ)) := by positivity
  calc ((discComp A B).toNat : ℝ)
      ≤ ((14 * k * (B.card + k) / b : ℕ) : ℝ) := by exact_mod_cast htoNat
    _ ≤ (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ))) / (b : ℝ) := hdiv_le
    _ = (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ))) * (1 / (b : ℝ)) := by ring
    _ ≤ (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ))) * ((2 * Real.log 2) / Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv hnum_nn
    _ ≤ (28 / Real.log 2) * ((k : ℝ) * ((B.card : ℝ) + (k : ℝ)) / Real.log (k : ℝ)) := by
        -- Wait: `Real.log 2 < 1`, so `2 * Real.log 2 ≤ 2 / Real.log 2`.
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hsq : Real.log 2 * Real.log 2 ≤ 1 := by nlinarith
        have hratio : 2 * Real.log 2 ≤ 2 / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]; linarith
        have hfactor : (0 : ℝ) ≤ 14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ)) / Real.log (k : ℝ) := by
          positivity
        have heq1 : (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ))) *
            ((2 * Real.log 2) / Real.log (k : ℝ)) =
            (2 * Real.log 2) * (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ)) / Real.log (k : ℝ)) := by
          ring
        have heq2 : (28 / Real.log 2) *
            ((k : ℝ) * ((B.card : ℝ) + (k : ℝ)) / Real.log (k : ℝ)) =
            (2 / Real.log 2) * (14 * (k : ℝ) * ((B.card : ℝ) + (k : ℝ)) / Real.log (k : ℝ)) := by
          ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hratio hfactor

/-! ## 2. Lemma 11 (`l:complex_sets`): Counting Bound and Existence of Complex Sets -/

/-- The family of subsets `A ⊆ Γ` with discrete complexity strictly less than `s`. -/
noncomputable def lowCompSets {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : Finset (Finset Γ)) (s : ℕ) : Finset (Finset Γ) := by
  classical
  exact Finset.univ.filter fun A ↦ discComp A B < (s : ℕ∞)

/-- Membership characterization of `lowCompSets`. -/
@[simp] theorem mem_lowCompSets {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : Finset (Finset Γ)) (s : ℕ) (A : Finset Γ) :
    A ∈ lowCompSets B s ↔ discComp A B < (s : ℕ∞) := by
  classical
  simp [lowCompSets]

/-- Syntactic straight-line program code of exact length `r` over `m` generators:
step `j` picks an operation and two operand indices strictly below `m + j`. -/
private abbrev ProgCode (m r : ℕ) : Type :=
  (j : Fin r) → Bool × Fin (m + j.1) × Fin (m + j.1)

/-- Evaluate the `i`-th pool entry (`i < m + r`) of a syntactic code `c : ProgCode m r`. -/
private def evalCodeAt {Γ : Type*} [DecidableEq Γ] {m r : ℕ}
    (gens : Fin m → Finset Γ) (c : ProgCode m r) : (i : ℕ) → i < m + r → Finset Γ
  | i, hi =>
    if him : i < m then
      gens ⟨i, him⟩
    else
      let j : Fin r := ⟨i - m, by omega⟩
      let (op, i₁, i₂) := c j
      let X₁ := evalCodeAt gens c i₁.1 (by have := i₁.2; dsimp only [j] at this; omega)
      let X₂ := evalCodeAt gens c i₂.1 (by have := i₂.2; dsimp only [j] at this; omega)
      if op then X₁ ∪ X₂ else X₁ ∩ X₂
termination_by i _ => i
decreasing_by
  · have := i₁.2; dsimp only [j] at this; omega
  · have := i₂.2; dsimp only [j] at this; omega

/-- Every valid sequence `P` of exact length `r` starting from `B` can be encoded as a
`ProgCode B.card r` whose table matches `endPool B P`. -/
private theorem exists_progCode_of_validSteps {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (P : List (GenStep Γ)) (hv : ValidSteps B P) :
    let gens : Fin B.card → Finset Γ :=
      fun i ↦ B.toList.get ⟨i.1, by rw [Finset.length_toList]; exact i.2⟩
    ∃ c : ProgCode B.card P.length,
      (∀ X ∈ endPool B P, ∃ (i : ℕ) (hi : i < B.card + P.length), evalCodeAt gens c i hi = X) ∧
      (∀ hne : P ≠ [],
        evalCodeAt gens c (B.card + P.length - 1)
          (by have := List.length_pos_of_ne_nil hne; omega) = (P.getLast hne).eval) := by
  intro gens
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨fun j ↦ Fin.elim0 j, fun X hX ↦ ?_, fun hne ↦ absurd rfl hne⟩
    rw [endPool_nil] at hX
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hX)
    have hlen_eq : B.toList.length = B.card := Finset.length_toList B
    have hlt : idx.1 < B.card := by have := idx.2; omega
    refine ⟨idx.1, by simp [hlt], ?_⟩
    rw [evalCodeAt, dite_eq_left hlt]
    exact hidx
  | append_singleton P s ih =>
    rw [validSteps_append, validSteps_singleton] at hv
    rcases hv with ⟨hvP, hl, hr⟩
    obtain ⟨c₀, hpool₀, _⟩ := ih hvP
    obtain ⟨il, hil, hleval⟩ := hpool₀ s.lhs hl
    obtain ⟨ir, hir, hreval⟩ := hpool₀ s.rhs hr
    have hlen : (P ++ [s]).length = P.length + 1 := by simp
    let c : ProgCode B.card (P ++ [s]).length := fun j ↦
      if hj : j.1 < P.length then
        c₀ ⟨j.1, hj⟩
      else
        (s.op == .union, ⟨il, by omega⟩, ⟨ir, by omega⟩)
    have hagree : ∀ (i : ℕ) (hi₀ : i < B.card + P.length)
        (hi : i < B.card + (P ++ [s]).length),
        evalCodeAt gens c i hi = evalCodeAt gens c₀ i hi₀ := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        intro hi₀ hi
        rw [evalCodeAt, evalCodeAt]
        split_ifs with him
        · rfl
        · have hjlt : i - B.card < P.length := by omega
          have hc_eq : c ⟨i - B.card, by omega⟩ = c₀ ⟨i - B.card, hjlt⟩ := by
            simp [c, hjlt]
          dsimp only
          rw [hc_eq]
          set t := c₀ ⟨i - B.card, hjlt⟩
          have ht1 : t.2.1.1 < i := by have := t.2.1.2; dsimp only at this; omega
          have ht2 : t.2.2.1 < i := by have := t.2.2.2; dsimp only at this; omega
          have h1 := ihi t.2.1.1 ht1 (by omega) (by omega)
          have h2 := ihi t.2.2.1 ht2 (by omega) (by omega)
          rw [h1, h2]
    have hlast_eval : evalCodeAt gens c (B.card + P.length) (by omega) = s.eval := by
      rw [evalCodeAt, dite_eq_right (by omega)]
      have hsub_eq : B.card + P.length - B.card = P.length := by omega
      have hc_last : c ⟨B.card + P.length - B.card, by omega⟩ =
          (s.op == .union, ⟨il, by dsimp only; omega⟩, ⟨ir, by dsimp only; omega⟩) := by
        simp [c, hsub_eq]
      dsimp only
      rw [hc_last]
      dsimp only
      rw [hagree il hil _, hagree ir hir _, hleval, hreval]
      rcases s with ⟨op, sl, sr⟩
      cases op <;> simp
    refine ⟨c, ?_, ?_⟩
    · intro X hX
      rw [endPool_append, endPool_cons, endPool_nil] at hX
      rcases Finset.mem_insert.mp hX with rfl | hXP
      · exact ⟨B.card + P.length, by omega, hlast_eval⟩
      · obtain ⟨i, hi₀, heq⟩ := hpool₀ X hXP
        exact ⟨i, by omega, (hagree i hi₀ (by omega)).trans heq⟩
    · intro hne
      rw [List.getLast_append_singleton]
      convert hlast_eval using 2
      omega

/-- **Quantitative counting bound for Lemma 11 (`l:complex_sets`)**:
for every generator family `B` and threshold `s`, the number of sets `A ⊆ Γ` with
`D(A | B) < s` is at most `2 ^ (3 * (s - 1) * Nat.clog 2 (B.card + s))`
(and in particular at most `2 ^ (3 * s * Nat.clog 2 (B.card + s))`). -/
theorem card_lowCompSets_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : Finset (Finset Γ)) (s : ℕ) :
    (lowCompSets B s).card ≤ 2 ^ (3 * (s - 1) * Nat.clog 2 (B.card + s)) := by
  classical
  by_cases hs : s ≤ 1
  · have hemp : lowCompSets B s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_lowCompSets] at hA
      have h1 : (1 : ℕ∞) ≤ discComp A B := one_le_discComp A B
      have hlt : (1 : ℕ∞) < (s : ℕ∞) := lt_of_le_of_lt h1 hA
      have : 1 < s := by exact_mod_cast hlt
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · by_cases hm : B.card = 0
    · have hBemp : B = ∅ := Finset.card_eq_zero.mp hm
      have hemp : lowCompSets B s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        rw [mem_lowCompSets] at hA
        have hreach : ReachableFrom A B :=
          discComp_ne_top_iff.mp (ne_top_of_lt hA)
        obtain ⟨P, hP⟩ := (reachableFrom_iff A B).mp hreach
        obtain ⟨hne, hv, _⟩ := (generatesFrom_iff B A P).mp hP
        cases P with
        | nil => exact hne rfl
        | cons st rest =>
          rw [validSteps_cons, hBemp] at hv
          exact Finset.notMem_empty _ hv.1
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · let r := s - 1
      have hr_pos : 1 ≤ r := by omega
      let gens : Fin B.card → Finset Γ :=
        fun i ↦ B.toList.get ⟨i.1, by rw [Finset.length_toList]; exact i.2⟩
      let decode : ProgCode B.card r → Finset Γ :=
        fun c ↦ evalCodeAt gens c (B.card + r - 1) (by omega)
      have hsub : lowCompSets B s ⊆ Finset.univ.image decode := by
        intro A hA
        rw [mem_lowCompSets] at hA
        have hreach : ReachableFrom A B := discComp_ne_top_iff.mp (ne_top_of_lt hA)
        obtain ⟨P, hP, hPlen⟩ := exists_generatesFrom_length_eq_discComp hreach
        have hPlen_le : P.length ≤ r := by
          have : (P.length : ℕ∞) < (s : ℕ∞) := hPlen ▸ hA
          have : P.length < s := by exact_mod_cast this
          omega
        -- Pad `P` with `r - P.length` copies of `A ∪ A` to exact length `r`.
        let pad : List (GenStep Γ) := List.replicate (r - P.length) ⟨.union, A, A⟩
        let Q : List (GenStep Γ) := P ++ pad
        have hQlen : Q.length = r := by
          simp only [Q, pad, List.length_append, List.length_replicate]; omega
        have hvQ : ValidSteps B Q := by
          rw [validSteps_append]
          refine ⟨hP.validSteps, ?_⟩
          have hApool : A ∈ endPool B P := mem_endPool_of_generatesFrom hP
          have hrep : ∀ (n : ℕ) (avail : Finset (Finset Γ)), A ∈ avail →
              ValidSteps avail (List.replicate n ⟨.union, A, A⟩) := by
            intro n
            induction n with
            | zero => intro avail _; simp
            | succ n ihn =>
              intro avail hAv
              rw [List.replicate_succ, validSteps_cons]
              exact ⟨hAv, hAv, ihn _ (Finset.mem_insert_of_mem hAv)⟩
          exact hrep (r - P.length) _ hApool
        have hQlast : ∀ hne : Q ≠ [], (Q.getLast hne).eval = A := by
          intro hne
          by_cases hpad : r - P.length = 0
          · have hQeq : Q = P := by simp [Q, pad, hpad]
            rcases (generatesFrom_iff B A P).mp hP with ⟨hneP, _, hPlast⟩
            simpa [hQeq] using hPlast
          · have hpad_ne : pad ≠ [] := by
              simp [pad, List.replicate_eq_nil_iff, hpad]
            rw [getLast_append_right P hne hpad_ne]
            have hgl : pad.getLast hpad_ne = ⟨.union, A, A⟩ :=
              List.eq_of_mem_replicate (List.getLast_mem hpad_ne)
            rw [hgl, GenStep.eval_union, Finset.union_idempotent]
        obtain ⟨c, _, hc_last⟩ := exists_progCode_of_validSteps B Q hvQ
        let c' : ProgCode B.card r := fun j ↦ c ⟨j.1, by omega⟩
        have hc'_eq : decode c' = A := by
          have hneQ : Q ≠ [] := fun hnil ↦ by
            have := congrArg List.length hnil; simp [hQlen] at this; omega
          have heq_eval : ∀ (i : ℕ) (hi1 : i < B.card + r) (hi2 : i < B.card + Q.length),
              evalCodeAt gens c' i hi1 = evalCodeAt gens c i hi2 := by
            intro i
            induction i using Nat.strongRecOn with
            | ind i ihi =>
              intro hi1 hi2
              rw [evalCodeAt, evalCodeAt]
              split_ifs with him
              · rfl
              · dsimp only [c']
                set t := c ⟨i - B.card, by omega⟩
                have ht1 : t.2.1.1 < i := by have := t.2.1.2; dsimp only at this; omega
                have ht2 : t.2.2.1 < i := by have := t.2.2.2; dsimp only at this; omega
                have h1 := ihi t.2.1.1 ht1 (by omega) (by omega)
                have h2 := ihi t.2.2.1 ht2 (by omega) (by omega)
                rw [h1, h2]
          calc decode c'
              = evalCodeAt gens c (B.card + Q.length - 1) (by omega) := by
                dsimp [decode]
                convert heq_eval (B.card + r - 1) (by omega) (by omega) using 2
                omega
            _ = (Q.getLast hneQ).eval := hc_last hneQ
            _ = A := hQlast hneQ
        exact Finset.mem_image.mpr ⟨c', Finset.mem_univ c', hc'_eq⟩
      let c := Nat.clog 2 (B.card + s)
      have hc_ge1 : 1 ≤ c := by
        have : 1 < B.card + s := by omega
        exact Nat.clog_pos (by decide) this
      have h2_le_2c : 2 ≤ 2 ^ c := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc_ge1
      have hms_le_2c : B.card + s ≤ 2 ^ c := Nat.le_pow_clog (by decide) (B.card + s)
      have hstep_le : ∀ j : Fin r, 2 * (B.card + j.1) * (B.card + j.1) ≤ 2 ^ (3 * c) := by
        intro j
        have hj : B.card + j.1 ≤ 2 ^ c := le_trans (by have := j.2; omega) hms_le_2c
        calc 2 * (B.card + j.1) * (B.card + j.1)
            ≤ 2 ^ c * (2 ^ c) * (2 ^ c) :=
              Nat.mul_le_mul (Nat.mul_le_mul h2_le_2c hj) hj
          _ = 2 ^ (3 * c) := by ring
      calc (lowCompSets B s).card
          ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (ProgCode B.card r)).card := Finset.card_image_le
        _ = ∏ j : Fin r, (2 * (B.card + j.1) * (B.card + j.1)) := by
            simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_prod,
              Fintype.card_bool, Fintype.card_fin, mul_assoc]
        _ ≤ ∏ _j : Fin r, 2 ^ (3 * c) :=
            Finset.prod_le_prod fun j _ ↦ hstep_le j
        _ = (2 ^ (3 * c)) ^ r := by simp
        _ = 2 ^ (3 * r * c) := by rw [← pow_mul]; ring_nf

/-- **Lemma 11 (`l:complex_sets`, Complex sets)**:
let `k = |Γ|` and `m = |B|`. If `3 * s * ⌈log₂(m + s)⌉ < k`, then there exists
a set `A ⊆ Γ` with `D(A | B) ≥ s`. -/
theorem exists_high_discComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : Finset (Finset Γ)) (s : ℕ)
    (h : 3 * s * Nat.clog 2 (B.card + s) < Fintype.card Γ) :
    ∃ A : Finset Γ, (s : ℕ∞) ≤ discComp A B := by
  have hlt : (lowCompSets B s).card < (Finset.univ : Finset (Finset Γ)).card := by
    have h1 := card_lowCompSets_le B s
    have hexp : 3 * (s - 1) * Nat.clog 2 (B.card + s) < Fintype.card Γ := by
      have : 3 * (s - 1) * Nat.clog 2 (B.card + s) ≤ 3 * s * Nat.clog 2 (B.card + s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.sub_le s 1))
      omega
    have hpow : 2 ^ (3 * (s - 1) * Nat.clog 2 (B.card + s)) < 2 ^ Fintype.card Γ :=
      Nat.pow_lt_pow_right (by decide) hexp
    have huniv : (Finset.univ : Finset (Finset Γ)).card = 2 ^ Fintype.card Γ := by
      simp
    omega
  obtain ⟨A, _, hAnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [mem_lowCompSets, not_lt] at hAnot
  exact ⟨A, hAnot⟩

end Papers.arxiv_2503_14117
