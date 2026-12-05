module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01114.RaisingBridge
public import Papers.arxiv_2511_01114.VertexOperators
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Basis
import TauCeti.Combinatorics.Young.Kostka

/-!
# Hall-Littlewood Orthogonality, Hopf Duality, and Skew-Separation Identities

Formalizes the orthogonality of the Hall-Littlewood bases `{Q_μ}` and `{B_μ}`, Hopf bialgebra
duality for the deformed inner product, comultiplication and plethystic sum rules, single-variable
specializations, graded adjoint bounds, and the `t`-Bernstein adjoint identities preparing
Lemma 5.2 of `main.tex` (`arXiv:2511.01114v1`, lines 289–300,
356–365, 855–856, 884–891, 923–926) under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2511_01114.deformedInner_hlQ_same`,
  `Papers.arxiv_2511_01114.deformedInner_hlB_same`,
  `Papers.arxiv_2511_01114.deformedInner_hlQ`,
  `Papers.arxiv_2511_01114.deformedInner_hlB`: orthogonality `(Q_λ, Q_μ)_t = c_λ(t) δ_{λ,μ}`
  and `(B_λ, B_μ)_t = c_λ(t) δ_{λ,μ}`.
- `Papers.arxiv_2511_01114.biDeformedInner`,
  `Papers.arxiv_2511_01114.comul_plethysticMap`,
  `Papers.arxiv_2511_01114.deformedInner_mul_eq_biDeformedInner_comul`: Hopf bialgebra duality
  for `(·, ·)_t`.
- `Papers.arxiv_2511_01114.comul_hlQ`, `Papers.arxiv_2511_01114.comul_hlB`,
  `Papers.arxiv_2511_01114.plethysmAdd_hlQ`, `Papers.arxiv_2511_01114.plethysmAdd_hlB`,
  `Papers.arxiv_2511_01114.plethysticAddZ_hlQ`: coproduct and alphabet-addition rules.
- `Papers.arxiv_2511_01114.qGen_adjoint_tBernsteinQ`,
  `Papers.arxiv_2511_01114.sum_tBernsteinQ_qGen_adjoint`,
  `Papers.arxiv_2511_01114.hlSkewQ_partitionCons_sub`,
  `Papers.arxiv_2511_01114.hlSkewB_partitionCons_sub`: adjoint commutator identities and
  disconnected skew-partition separation `Q_{(n, λ)/(n - k)} = q_k Q_λ`.

## Source correspondence
- Section 2.4 (`arXiv:2511.01114v1`, lines 289–300): `deformedInner_hlQ_same`,
  `deformedInner_hlB_same`, `deformedInner_hlQ`, `deformedInner_hlB`, `hlSkewQ_eq_sum`,
  `hlSkewB_eq_sum`.
- Section 2.6 & Section 5.1 (`arXiv:2511.01114v1`, lines 356–365, 855–856, 923–926):
  `comul_hlQ`, `comul_hlB`, `plethysmAdd_hlQ`, `plethysmAdd_hlB`, `evalZAlgHom_hlQ`,
  `plethysticAddZ_hlQ`, `symDegBound_betaAdjointNegInvZ_coeff_le`, `antipodeAlgEquiv_hlQ`,
  `antipodeAlgEquiv_hlB`.
- Section 5.1 (`arXiv:2511.01114v1`, lines 884–891): `qGen_adjoint_tBernsteinQ`,
  `sum_tBernsteinQ_qGen_adjoint`, `hlSkewQ_partitionCons_sub`, `hlSkewB_partitionCons_sub`.

## Formalization Notes
None (uses the corrected skew normalization `c_μ(t)(Q_{λ/μ}, Q_ν)_t = (Q_λ, Q_μ Q_ν)_t` from
`InnerProduct.lean`).
-/

public section

namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset DirectSum MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

/-! ### 1. Raising-operator dominance and Hall-Littlewood orthogonality -/

section Orthogonality

private lemma multiset_sum_le_sum_take_of_pairwise :
    ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
      ∀ (S : Multiset ℕ) (k : ℕ), S ≤ ↑l → S.card ≤ k → S.sum ≤ (l.take k).sum
  | [], _, S, k, hS, _ => by
    have h0 : S = 0 := Multiset.le_zero.mp (by simpa using hS)
    simp [h0]
  | a :: l', hl, S, 0, _, hk => by
    have h0 : S = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hk)
    simp [h0]
  | a :: l', hl, S, k + 1, hS, hk => by
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    rw [List.take_succ_cons, List.sum_cons]
    by_cases haS : a ∈ S
    · have hcons : a ::ₘ S.erase a = S := Multiset.cons_erase haS
      have hS' : S.erase a ≤ ↑l' := by
        rw [← hcons, ← Multiset.cons_coe, Multiset.le_iff_count] at hS
        rw [Multiset.le_iff_count]
        intro x
        have hx := hS x
        simp only [Multiset.count_cons] at hx
        split_ifs at hx <;> omega
      have hk' : (S.erase a).card ≤ k := by
        have hc := congrArg Multiset.card hcons
        rw [Multiset.card_cons] at hc
        omega
      have ih := multiset_sum_le_sum_take_of_pairwise l' hl' (S.erase a) k hS' hk'
      rw [← hcons, Multiset.sum_cons]
      exact Nat.add_le_add_left ih a
    · have hS' : S ≤ ↑l' := by
        rw [Multiset.le_iff_count] at hS ⊢
        intro x
        by_cases hxa : x = a
        · subst hxa
          rw [Multiset.count_eq_zero.mpr haS]
          exact Nat.zero_le _
        · have hx := hS x
          rwa [← Multiset.cons_coe, Multiset.count_cons_of_ne hxa] at hx
      rcases eq_or_ne S 0 with rfl | hne
      · simp
      · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
        have hba : b ≤ a := ha b (Multiset.mem_coe.mp (Multiset.mem_of_le hS' hb))
        have hcons : b ::ₘ S.erase b = S := Multiset.cons_erase hb
        have hS'' : S.erase b ≤ ↑l' := (Multiset.erase_le b S).trans hS'
        have hk' : (S.erase b).card ≤ k := by
          have hc := congrArg Multiset.card hcons
          rw [Multiset.card_cons] at hc
          omega
        have ih := multiset_sum_le_sum_take_of_pairwise l' hl' (S.erase b) k hS'' hk'
        rw [← hcons, Multiset.sum_cons]
        exact Nat.add_le_add hba ih

private lemma multiset_filter_pos_sum (M : Multiset ℕ) :
    (M.filter (0 < ·)).sum = M.sum := by
  have h := congrArg Multiset.sum (Multiset.filter_add_not (0 < ·) M)
  rw [Multiset.sum_add] at h
  nth_rw 2 [Multiset.sum_eq_zero (fun x hx ↦ ?_)] at h
  · rwa [add_zero] at h
  · have h' := (Multiset.mem_filter.mp hx).2; omega

private lemma multiset_filter_pos_prod {A : Type*} [CommMonoid A] (M : Multiset ℕ)
    (g : ℕ → A) (hg0 : g 0 = 1) :
    ((M.filter (0 < ·)).map g).prod = (M.map g).prod := by
  have h := congrArg (fun s : Multiset ℕ ↦ (s.map g).prod) (Multiset.filter_add_not (0 < ·) M)
  rw [Multiset.map_add, Multiset.prod_add] at h
  nth_rw 2 [Multiset.prod_eq_one] at h
  · rwa [mul_one] at h
  · intro y hy
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by have := (Multiset.mem_filter.mp hx).2; omega
    rw [hx0, hg0]

private lemma sum_fin_get : ∀ (v : List ℤ), (∑ s : Fin v.length, v.get s) = v.sum
  | [] => by simp
  | _ :: _ => by simp [Fin.sum_univ_succ]

private lemma sum_take_eq_sum_fin_lt :
    ∀ (l : List ℕ) (k : ℕ),
      (l.take k).sum = ∑ s : Fin l.length, if (s : ℕ) < k then l.get s else 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: l', k + 1 => by
    rw [List.take_succ_cons, List.sum_cons, sum_take_eq_sum_fin_lt l' k]
    simp [Fin.sum_univ_succ]

private lemma multiset_univ_fin_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val =
      0 ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ := by
  refine (Multiset.Nodup.ext Finset.univ.nodup
    (Multiset.nodup_cons.mpr ⟨by simp [Fin.succ_ne_zero],
      Finset.univ.nodup.map (Fin.succ_injective n)⟩)).mpr fun x ↦ ?_
  cases x using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_ne_zero]

private lemma multiset_univ_map_get :
    ∀ (l : List ℕ), (Finset.univ : Finset (Fin l.length)).val.map l.get = ↑l
  | [] => by
    have : IsEmpty (Fin ([] : List ℕ).length) := ⟨fun i ↦ Fin.elim0 i⟩
    simp
  | a :: l' => by
    rw [multiset_univ_fin_succ, Multiset.map_cons, Multiset.map_map]
    change a ::ₘ (Finset.univ : Finset (Fin l'.length)).val.map l'.get = ↑(a :: l')
    rw [multiset_univ_map_get l', Multiset.cons_coe]

private theorem sum_raiseShift_eq_aux {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) :
    ∑ s : Fin m, raiseShift v f s = ∑ s : Fin m, v s := by
  have hsplit : ∀ s, raiseShift v f s = v s +
      ((∑ p : RaisePair m, if p.1.1 = s then (f p : ℤ) else 0) -
        ∑ p : RaisePair m, if p.1.2 = s then (f p : ℤ) else 0) := fun s ↦ by
    rw [raiseShift_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ s : Fin m, ∑ p : RaisePair m, (if p.1.1 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, (f p : ℤ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have h2 : ∑ s : Fin m, ∑ p : RaisePair m, (if p.1.2 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, (f p : ℤ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2, sub_self, add_zero]

private theorem sum_raiseShift_prefix {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) (k : ℕ) :
    (∑ s : Fin m, if (s : ℕ) < k then raiseShift v f s else 0) =
      (∑ s : Fin m, if (s : ℕ) < k then v s else 0) +
        ∑ p : RaisePair m, if (p.1.1 : ℕ) < k ∧ k ≤ (p.1.2 : ℕ) then (f p : ℤ) else 0 := by
  have hsplit : ∀ s : Fin m,
      (if (s : ℕ) < k then raiseShift v f s else 0) =
        (if (s : ℕ) < k then v s else 0) +
          ((∑ p : RaisePair m, if (s : ℕ) < k ∧ p.1.1 = s then (f p : ℤ) else 0) -
            ∑ p : RaisePair m, if (s : ℕ) < k ∧ p.1.2 = s then (f p : ℤ) else 0) := fun s ↦ by
    by_cases hs : (s : ℕ) < k
    · simp only [hs, ↓reduceIte, true_and, raiseShift_def]; ring
    · simp [hs]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ s : Fin m, ∑ p : RaisePair m,
      if (s : ℕ) < k ∧ p.1.1 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, if (p.1.1 : ℕ) < k then (f p : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p.1.1]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro hp; exact absurd (Finset.mem_univ p.1.1) hp
  have h2 : (∑ s : Fin m, ∑ p : RaisePair m,
      if (s : ℕ) < k ∧ p.1.2 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, if (p.1.2 : ℕ) < k then (f p : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p.1.2]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro hp; exact absurd (Finset.mem_univ p.1.2) hp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlt : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
  by_cases h1k : (p.1.1 : ℕ) < k
  · by_cases h2k : (p.1.2 : ℕ) < k
    · simp [h1k, h2k, not_le.mpr h2k]
    · simp [h1k, h2k, not_lt.mp h2k]
  · have h2k : ¬ (p.1.2 : ℕ) < k := by omega
    simp [h1k, h2k]

private theorem raiseShift_partition_dominates (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition)
    (f : RaiseCfg (partitionToIntList μ).length (raiseBound (partitionToIntList μ)))
    (hnonneg : ∀ s, 0 ≤ raiseShift (fun s ↦ (partitionToIntList μ).get s) f s) :
    ∃ κ : n.Partition,
      (∀ t : R,
        (∏ s : Fin (partitionToIntList μ).length,
          qGen R t (raiseShift (fun s ↦ (partitionToIntList μ).get s) f s)) = qPart R t κ) ∧
      κ.Dominates μ ∧
      ((∃ p, (f p : ℕ) ≠ 0) → κ ≠ μ) ∧
      ((∀ p, (f p : ℕ) = 0) →
        κ = μ ∧ ∀ t : R, (∏ p, raiseWeight t (f p)) = 1) := by
  let v := partitionToIntList μ
  let m := v.length
  let u := μ.parts.sort (· ≥ ·)
  let eLen : Fin m ≃ Fin u.length :=
    (Fin.castOrderIso (by simp [m, v, u])).toEquiv
  let w : Fin m → ℕ := fun s ↦ (raiseShift (fun s ↦ v.get s) f s).toNat
  have hw_coe : ∀ s : Fin m, (w s : ℤ) = raiseShift (fun s ↦ v.get s) f s := fun s ↦
    Int.toNat_of_nonneg (hnonneg s)
  have hv_get : ∀ s : Fin m, v.get s = ((u.get (eLen s) : ℕ) : ℤ) := fun s ↦ by
    simp [v, u, eLen, partitionToIntList_def]
  let Mw : Multiset ℕ := (Finset.univ : Finset (Fin m)).val.map w
  let Pw : Multiset ℕ := Mw.filter (0 < ·)
  have hPw_sum : Pw.sum = n := by
    rw [multiset_filter_pos_sum]
    have hsum_w : Mw.sum = ∑ s : Fin m, w s := rfl
    rw [hsum_w]
    have hsum_int : ((∑ s : Fin m, w s : ℕ) : ℤ) = (n : ℤ) := by
      rw [Nat.cast_sum]
      simp_rw [hw_coe]
      rw [sum_raiseShift_eq_aux, sum_fin_get, sum_partitionToIntList]
    exact Int.ofNat.inj hsum_int
  let κ : n.Partition := ⟨Pw, fun {x} hx ↦ (Multiset.mem_filter.mp hx).2, hPw_sum⟩
  refine ⟨κ, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [qPart_eq_multiset_prod]
    dsimp only [κ]
    rw [multiset_filter_pos_prod Mw (fun r : ℕ ↦ qGen R t (r : ℤ)) (qGen_zero t)]
    have hprod : (Mw.map fun r : ℕ ↦ qGen R t (r : ℤ)).prod =
        ∏ s : Fin m, qGen R t ((w s : ℕ) : ℤ) := by
      dsimp only [Mw]
      rw [Multiset.map_map]
      rfl
    rw [hprod]
    exact Finset.prod_congr rfl fun s _ ↦ congrArg (qGen R t) (hw_coe s).symm
  · rw [Nat.Partition.dominates_iff]
    intro k
    let Sk : Multiset ℕ :=
      (((Finset.univ : Finset (Fin m)).filter (fun s : Fin m ↦ (s : ℕ) < k)).val.map w).filter
        (0 < ·)
    have hSk_le : Sk ≤ ↑(κ.parts.sort (· ≥ ·)) := by
      rw [Multiset.sort_eq]
      exact Multiset.filter_le_filter _
        (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ _)))
    have hSk_card : Sk.card ≤ k := by
      refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
      rw [Multiset.card_map, ← Finset.card_def]
      have hsub : ((Finset.univ : Finset (Fin m)).filter (fun s : Fin m ↦ (s : ℕ) < k)).map
          ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range k := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨s, hs, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      simpa using Finset.card_le_card hsub
    have hSk_sum : Sk.sum = ∑ s : Fin m, if (s : ℕ) < k then w s else 0 := by
      rw [multiset_filter_pos_sum, ← Finset.sum_filter]
      rfl
    have hdom_k := multiset_sum_le_sum_take_of_pairwise (κ.parts.sort (· ≥ ·))
      (κ.parts.pairwise_sort (· ≥ ·)) Sk k hSk_le hSk_card
    rw [hSk_sum] at hdom_k
    refine le_trans ?_ hdom_k
    rw [sum_take_eq_sum_fin_lt u k]
    have heq_u : (∑ s : Fin u.length, if (s : ℕ) < k then u.get s else 0) =
        ∑ s : Fin m, if (s : ℕ) < k then u.get (eLen s) else 0 := by
      rw [← Equiv.sum_comp eLen]
      exact Finset.sum_congr rfl fun s _ ↦ rfl
    rw [heq_u]
    apply Int.ofNat_le.mp
    rw [Nat.cast_sum, Nat.cast_sum]
    have hp := sum_raiseShift_prefix (fun s ↦ v.get s) f k
    have h1 : (∑ s : Fin m, ((if (s : ℕ) < k then u.get (eLen s) else 0 : ℕ) : ℤ)) =
        ∑ s : Fin m, if (s : ℕ) < k then v.get s else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs
        · exact (hv_get s).symm
        · rfl
    have h2 : (∑ s : Fin m, ((if (s : ℕ) < k then w s else 0 : ℕ) : ℤ)) =
        ∑ s : Fin m, if (s : ℕ) < k then raiseShift (fun s ↦ v.get s) f s else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs
        · exact hw_coe s
        · rfl
    rw [h1, h2, hp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  · rintro ⟨p, hp⟩ hκμ
    let k := (p.1.1 : ℕ) + 1
    let Sk : Multiset ℕ :=
      (((Finset.univ : Finset (Fin m)).filter (fun s : Fin m ↦ (s : ℕ) < k)).val.map w).filter
        (0 < ·)
    have hSk_le : Sk ≤ ↑(κ.parts.sort (· ≥ ·)) := by
      rw [Multiset.sort_eq]
      exact Multiset.filter_le_filter _
        (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ _)))
    have hSk_card : Sk.card ≤ k := by
      refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
      rw [Multiset.card_map, ← Finset.card_def]
      have hsub : ((Finset.univ : Finset (Fin m)).filter (fun s : Fin m ↦ (s : ℕ) < k)).map
          ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range k := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨s, hs, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      simpa using Finset.card_le_card hsub
    have hSk_sum : Sk.sum = ∑ s : Fin m, if (s : ℕ) < k then w s else 0 := by
      rw [multiset_filter_pos_sum, ← Finset.sum_filter]
      rfl
    have hdom_k := multiset_sum_le_sum_take_of_pairwise (κ.parts.sort (· ≥ ·))
      (κ.parts.pairwise_sort (· ≥ ·)) Sk k hSk_le hSk_card
    rw [hSk_sum] at hdom_k
    have hlt_z : (∑ s : Fin m, if (s : ℕ) < k then v.get s else 0) <
        ∑ s : Fin m, if (s : ℕ) < k then raiseShift (fun s ↦ v.get s) f s else 0 := by
      rw [sum_raiseShift_prefix]
      have hpos : (0 : ℤ) < ∑ q : RaisePair m,
          if (q.1.1 : ℕ) < k ∧ k ≤ (q.1.2 : ℕ) then (f q : ℤ) else 0 := by
        refine lt_of_lt_of_le (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hp)) ?_
        refine (Finset.single_le_sum (fun q _ ↦ by split_ifs <;> positivity)
          (Finset.mem_univ p)).trans_eq' ?_
        have hp2 : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
        simp [k, hp2]
      linarith
    have h1 : (∑ s : Fin m, ((if (s : ℕ) < k then u.get (eLen s) else 0 : ℕ) : ℤ)) =
        ∑ s : Fin m, if (s : ℕ) < k then v.get s else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs
        · exact (hv_get s).symm
        · rfl
    have h2 : (∑ s : Fin m, ((if (s : ℕ) < k then w s else 0 : ℕ) : ℤ)) =
        ∑ s : Fin m, if (s : ℕ) < k then raiseShift (fun s ↦ v.get s) f s else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs
        · exact hw_coe s
        · rfl
    rw [← h1, ← h2, ← Nat.cast_sum, ← Nat.cast_sum, Int.ofNat_lt] at hlt_z
    have heq_u : (∑ s : Fin u.length, if (s : ℕ) < k then u.get s else 0) =
        ∑ s : Fin m, if (s : ℕ) < k then u.get (eLen s) else 0 := by
      rw [← Equiv.sum_comp eLen]
      exact Finset.sum_congr rfl fun s _ ↦ rfl
    have hlt_take : (u.take k).sum < ((κ.parts.sort (· ≥ ·)).take k).sum := by
      rw [sum_take_eq_sum_fin_lt u k, heq_u]
      exact lt_of_lt_of_le hlt_z hdom_k
    dsimp only [u] at hlt_take
    rw [hκμ] at hlt_take
    exact lt_irrefl _ hlt_take
  · intro hf0
    have hw_eq : w = fun s ↦ u.get (eLen s) := funext fun s ↦ by
      apply Int.ofNat.inj
      change (w s : ℤ) = ((u.get (eLen s) : ℕ) : ℤ)
      rw [hw_coe, raiseShift_def, hv_get]
      simp [hf0]
    have hMw : Mw = μ.parts := by
      dsimp only [Mw]
      rw [hw_eq]
      have huniv : (Finset.univ : Finset (Fin m)).val.map eLen =
          (Finset.univ : Finset (Fin u.length)).val :=
        (Multiset.Nodup.ext (Finset.univ.nodup.map eLen.injective) Finset.univ.nodup).mpr
          fun x ↦ by simp
      have hmap : (Finset.univ : Finset (Fin m)).val.map (fun s ↦ u.get (eLen s)) =
          (Finset.univ : Finset (Fin u.length)).val.map u.get := by
        rw [← huniv, Multiset.map_map]
        rfl
      rw [hmap, multiset_univ_map_get]
      exact Multiset.sort_eq μ.parts (· ≥ ·)
    have hκ : κ = μ := by
      apply Nat.Partition.ext
      dsimp only [κ, Pw]
      rw [hMw]
      exact Multiset.filter_eq_self.mpr fun _ ha ↦ μ.parts_pos ha
    refine ⟨hκ, fun t ↦ ?_⟩
    exact Finset.prod_eq_one fun p _ ↦ by rw [hf0 p, raiseWeight_zero]

section FieldOrthogonality

variable {F : Type*} [Field F] [CharZero F]

/-- Upper-triangular pairing of `hlQ` with monomial symmetric functions `m_λ`. -/
theorem deformedInner_hlQ_stableMsymm_eq_zero_of_not_dominates {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ lam : n.Partition)
    (hnd : ¬ lam.Dominates μ) :
    deformedInner F t (hlQ F t μ) (DirectSum.of _ n (stableMsymm F lam)) = 0 := by
  rw [hlQ_def, hlQComp_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hnonneg : ∀ s, 0 ≤ raiseShift (fun s ↦ (partitionToIntList μ).get s) f s
  · obtain ⟨κ, hq, hdom, _, _⟩ := raiseShift_partition_dominates F μ f hnonneg
    rw [hq t, deformedInner_qPart_stableMsymm ht κ lam,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd (by rwa [← h]))), mul_zero]
  · push Not at hnonneg
    rcases hnonneg with ⟨s, hs⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (qGen_of_neg t hs), map_zero,
      LinearMap.zero_apply, mul_zero]

/-- Unit diagonal pairing `(Q_μ, m_μ)_t = 1`. -/
theorem deformedInner_hlQ_stableMsymm_self {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ : n.Partition) :
    deformedInner F t (hlQ F t μ) (DirectSum.of _ n (stableMsymm F μ)) = 1 := by
  rw [hlQ_def, hlQComp_def, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single 0]
  · have hnonneg : ∀ s, 0 ≤ raiseShift (fun s ↦ (partitionToIntList μ).get s)
        (0 : RaiseCfg (partitionToIntList μ).length (raiseBound (partitionToIntList μ))) s :=
      fun s ↦ by
        rw [raiseShift_def]
        have hs1 : (∑ p : RaisePair (partitionToIntList μ).length,
            if p.1.1 = s then (((0 : RaiseCfg (partitionToIntList μ).length
              (raiseBound (partitionToIntList μ))) p : ℕ) : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            split_ifs
            · exact congrArg (Nat.cast : ℕ → ℤ)
                (Fin.val_zero (raiseBound (partitionToIntList μ) + 1))
            · rfl
        have hs2 : (∑ p : RaisePair (partitionToIntList μ).length,
            if p.1.2 = s then (((0 : RaiseCfg (partitionToIntList μ).length
              (raiseBound (partitionToIntList μ))) p : ℕ) : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            split_ifs
            · exact congrArg (Nat.cast : ℕ → ℤ)
                (Fin.val_zero (raiseBound (partitionToIntList μ) + 1))
            · rfl
        rw [hs1, hs2, add_zero, sub_zero]
        exact le_of_lt (mem_partitionToIntList_pos (List.get_mem _ _))
    obtain ⟨κ, hq, _, _, hzero⟩ := raiseShift_partition_dominates F μ 0 hnonneg
    obtain ⟨hκ, hwt⟩ := hzero fun _ ↦ Fin.val_zero (raiseBound (partitionToIntList μ) + 1)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hwt t, one_mul, hq t, hκ,
      deformedInner_qPart_stableMsymm ht μ μ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · intro f _ hf
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hnonneg : ∀ s, 0 ≤ raiseShift (fun s ↦ (partitionToIntList μ).get s) f s
    · obtain ⟨κ, hq, _, hne, _⟩ := raiseShift_partition_dominates F μ f hnonneg
      have hex : ∃ p, (f p : ℕ) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf (funext fun p ↦ Fin.ext (hall p))
      rw [hq t, deformedInner_qPart_stableMsymm ht κ μ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hne hex)), mul_zero]
    · push Not at hnonneg
      rcases hnonneg with ⟨s, hs⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (qGen_of_neg t hs), map_zero,
        LinearMap.zero_apply, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

omit [CharZero F] in
private theorem stableSchurBasis_repr_stableHallLittlewoodP_eq_zero_aux {n : ℕ}
    (ν kap : n.Partition) (t : F) (hnd : ¬ ν.Dominates kap) :
    (stableSchurBasis F n).repr (TauCeti.stableHallLittlewoodP F ν t) kap = 0 := by
  rw [stableSchurBasis_repr_apply (le_rfl : n ≤ n)]
  have hproj : stableSymmetricProj F n n (TauCeti.stableHallLittlewoodP F ν t) =
      ⟨hallLittlewoodP F n (ofPartition ν) t,
        hallLittlewoodP_mem_symmetricHomogeneousSubmodule ν t⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stableHallLittlewoodP ν t)
  rw [hproj]
  exact schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates
    ⟨ν, by simpa using ν.card_parts_le⟩
    (partitionEquivSchurIndex (Fin n) n (by simp) kap) t (by simpa using hnd)

omit [CharZero F] in
private theorem stableSchurBasis_repr_stableHallLittlewoodP_self_aux {n : ℕ}
    (ν : n.Partition) (t : F) :
    (stableSchurBasis F n).repr (TauCeti.stableHallLittlewoodP F ν t) ν = 1 := by
  rw [stableSchurBasis_repr_apply (le_rfl : n ≤ n)]
  have hproj : stableSymmetricProj F n n (TauCeti.stableHallLittlewoodP F ν t) =
      ⟨hallLittlewoodP F n (ofPartition ν) t,
        hallLittlewoodP_mem_symmetricHomogeneousSubmodule ν t⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stableHallLittlewoodP ν t)
  have hidx : partitionEquivSchurIndex (Fin n) n (by simp) ν =
      ⟨ν, by simpa using ν.card_parts_le⟩ :=
    Subtype.ext (partitionEquivSchurIndex_apply (Fin n) n (by simp) ν)
  rw [hproj, hidx]
  exact schurPolyBasis_repr_hallLittlewoodP_self ⟨ν, by simpa using ν.card_parts_le⟩ t

private theorem deformedInner_hlQ_stableSchur_eq_zero_of_not_dominates {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ kap : n.Partition)
    (hnd : ¬ kap.Dominates μ) :
    deformedInner F t (hlQ F t μ) (DirectSum.of _ n (stableSchur F kap)) = 0 := by
  rw [stableSchur_eq_sum_kostkaNumber_smul_stableMsymm kap, map_sum, map_sum]
  refine Finset.sum_eq_zero fun lam _ ↦ ?_
  rw [DirectSum.of_smul, map_smul, smul_eq_mul]
  by_cases hdom : kap.Dominates lam
  · rw [deformedInner_hlQ_stableMsymm_eq_zero_of_not_dominates ht μ lam
      (fun h ↦ hnd (hdom.trans h)), mul_zero]
  · rw [kostkaNumber_eq_zero_of_not_dominates hdom, Nat.cast_zero, zero_mul]

private theorem deformedInner_hlQ_stableSchur_self {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ : n.Partition) :
    deformedInner F t (hlQ F t μ) (DirectSum.of _ n (stableSchur F μ)) = 1 := by
  rw [stableSchur_eq_sum_kostkaNumber_smul_stableMsymm μ, map_sum, map_sum]
  rw [Finset.sum_eq_single μ]
  · rw [kostkaNumber_self, Nat.cast_one, one_smul, deformedInner_hlQ_stableMsymm_self ht μ]
  · intro lam _ hne
    rw [DirectSum.of_smul, map_smul, smul_eq_mul]
    by_cases hdom : μ.Dominates lam
    · rw [deformedInner_hlQ_stableMsymm_eq_zero_of_not_dominates ht μ lam
        (fun h ↦ hne (hdom.antisymm h).symm), mul_zero]
    · rw [kostkaNumber_eq_zero_of_not_dominates hdom, Nat.cast_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ μ) hmem

/-- Upper-triangular pairing of `hlQ` with Macdonald's `P_ν(X; t)`. -/
theorem deformedInner_hlQ_stableHallLittlewoodP_eq_zero_of_not_dominates {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ ν : n.Partition)
    (hnd : ¬ ν.Dominates μ) :
    deformedInner F t (hlQ F t μ)
      (DirectSum.of _ n (TauCeti.stableHallLittlewoodP F ν t)) = 0 := by
  rw [← (stableSchurBasis F n).sum_repr (TauCeti.stableHallLittlewoodP F ν t), map_sum, map_sum]
  refine Finset.sum_eq_zero fun kap _ ↦ ?_
  rw [stableSchurBasis_apply, DirectSum.of_smul, map_smul, smul_eq_mul]
  by_cases hdom : ν.Dominates kap
  · rw [deformedInner_hlQ_stableSchur_eq_zero_of_not_dominates ht μ kap
      (fun h ↦ hnd (hdom.trans h)), mul_zero]
  · rw [stableSchurBasis_repr_stableHallLittlewoodP_eq_zero_aux ν kap t hdom, zero_mul]

/-- Unit diagonal pairing `(Q_μ, P_μ)_t = 1`. -/
theorem deformedInner_hlQ_stableHallLittlewoodP_self {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ : n.Partition) :
    deformedInner F t (hlQ F t μ)
      (DirectSum.of _ n (TauCeti.stableHallLittlewoodP F μ t)) = 1 := by
  rw [← (stableSchurBasis F n).sum_repr (TauCeti.stableHallLittlewoodP F μ t), map_sum, map_sum]
  rw [Finset.sum_eq_single μ]
  · rw [stableSchurBasis_repr_stableHallLittlewoodP_self_aux μ t, one_smul,
      stableSchurBasis_apply, deformedInner_hlQ_stableSchur_self ht μ]
  · intro kap _ hne
    rw [stableSchurBasis_apply, DirectSum.of_smul, map_smul, smul_eq_mul]
    by_cases hdom : μ.Dominates kap
    · rw [deformedInner_hlQ_stableSchur_eq_zero_of_not_dominates ht μ kap
        (fun h ↦ hne (hdom.antisymm h).symm), mul_zero]
    · rw [stableSchurBasis_repr_stableHallLittlewoodP_eq_zero_aux μ kap t hdom, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ μ) hmem

/-- **Hall-Littlewood orthogonality** within degree `n`: `(Q_μ, Q_ν)_t = c_μ(t) δ_{μ,ν}`
(`main.tex` L290). -/
theorem deformedInner_hlQ_same {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ ν : n.Partition) :
    deformedInner F t (hlQ F t μ) (hlQ F t ν) = if μ = ν then hlC t μ else 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    nth_rw 2 [hlQ_eq_of_stableHallLittlewoodQ]
    rw [TauCeti.stableHallLittlewoodQ_def, DirectSum.of_smul, map_smul, smul_eq_mul,
      deformedInner_hlQ_stableHallLittlewoodP_self ht μ, mul_one, hlC_def]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν)]
    by_cases hdom : ν.Dominates μ
    · have hnd : ¬ μ.Dominates ν := fun h ↦ hμν (h.antisymm hdom)
      rw [deformedInner_comm]
      nth_rw 2 [hlQ_eq_of_stableHallLittlewoodQ]
      rw [TauCeti.stableHallLittlewoodQ_def, DirectSum.of_smul, map_smul, smul_eq_mul,
        deformedInner_hlQ_stableHallLittlewoodP_eq_zero_of_not_dominates ht ν μ hnd, mul_zero]
    · nth_rw 2 [hlQ_eq_of_stableHallLittlewoodQ]
      rw [TauCeti.stableHallLittlewoodQ_def, DirectSum.of_smul, map_smul, smul_eq_mul,
        deformedInner_hlQ_stableHallLittlewoodP_eq_zero_of_not_dominates ht μ ν hdom, mul_zero]

/-- **Dual Hall-Littlewood orthogonality** within degree `n`: `(B_μ, B_ν)_t = c_μ(t) δ_{μ,ν}`
(`main.tex` L291). -/
theorem deformedInner_hlB_same {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ ν : n.Partition) :
    deformedInner F t (hlB F t μ) (hlB F t ν) = if μ = ν then hlC t μ else 0 := by
  rw [← omega_hlQ, ← omega_hlQ, deformedInner_omega, deformedInner_hlQ_same ht μ ν]

/-- **Cross-degree Hall-Littlewood orthogonality**: `(Q_μ, Q_ν)_t = c_μ(t) δ_{(n,μ),(m,ν)}`. -/
theorem deformedInner_hlQ {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (μ : n.Partition) (ν : m.Partition) :
    deformedInner F t (hlQ F t μ) (hlQ F t ν) =
      if (⟨n, μ⟩ : Σ d, d.Partition) = ⟨m, ν⟩ then hlC t μ else 0 := by
  obtain rfl | hnm := eq_or_ne n m
  · have hiff : (⟨n, μ⟩ : Σ d, d.Partition) = ⟨n, ν⟩ ↔ μ = ν :=
      ⟨fun h ↦ (Sigma.mk.inj_iff.mp h).2.eq, fun h ↦ congrArg (Sigma.mk n) h⟩
    rw [deformedInner_hlQ_same (fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1) μ ν]
    exact if_congr hiff.symm rfl rfl
  · have hne : (⟨n, μ⟩ : Σ d, d.Partition) ≠ ⟨m, ν⟩ := fun h ↦ hnm (congrArg Sigma.fst h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hlQ_eq_of t μ, hlQ_eq_of t ν,
      deformedInner_of_ne t hnm]

/-- **Cross-degree dual orthogonality**: `(B_μ, B_ν)_t = c_μ(t) δ_{(n,μ),(m,ν)}`. -/
theorem deformedInner_hlB {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (μ : n.Partition) (ν : m.Partition) :
    deformedInner F t (hlB F t μ) (hlB F t ν) =
      if (⟨n, μ⟩ : Σ d, d.Partition) = ⟨m, ν⟩ then hlC t μ else 0 := by
  rw [← omega_hlQ, ← omega_hlQ, deformedInner_omega, deformedInner_hlQ ht μ ν]

/-- Expansion of a homogeneous degree-`n` element in the `Q_ν` basis. -/
theorem eq_sum_hlQ_of_degree {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) {f : SymmetricFunction F}
    (hf : ∀ d, d ≠ n → f d = 0) :
    f = ∑ ν : n.Partition,
      ((hlC t ν)⁻¹ * deformedInner F t f (hlQ F t ν)) • hlQ F t ν := by
  have hf_of : f = DirectSum.of _ n (f n) := by
    refine DirectSum.ext fun d ↦ ?_
    obtain rfl | hdn := eq_or_ne d n
    · simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hdn, hf d hdn]
  have hfn : DirectSum.of (fun i ↦ stableSymmetricSubmodule F i) n (f n) =
      ∑ κ : n.Partition, (hlQBasis F n ht).repr (f n) κ • hlQ F t κ := by
    conv_lhs => rw [← (hlQBasis F n ht).sum_repr (f n)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [DirectSum.of_smul, hlQBasis_apply, ← hlQ_eq_of]
  rw [hf_of, hfn]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single ν]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, deformedInner_hlQ_same ht ν ν,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_comm _ (hlC t ν),
      inv_mul_cancel_left₀ (hlC_ne_zero_of_Icc ht ν)]
  · intro κ _ hκν
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, deformedInner_hlQ_same ht κ ν,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hκν), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ ν) hmem

/-- Expansion of a homogeneous degree-`n` element in the `B_ν` basis. -/
theorem eq_sum_hlB_of_degree {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) {f : SymmetricFunction F}
    (hf : ∀ d, d ≠ n → f d = 0) :
    f = ∑ ν : n.Partition,
      ((hlC t ν)⁻¹ * deformedInner F t f (hlB F t ν)) • hlB F t ν := by
  have hω : ∀ d, d ≠ n → (SymmetricFunction.omega F f) d = 0 := fun d hd ↦ by
    rw [SymmetricFunction.omega_apply_degree, hf d hd, map_zero]
  have h := congrArg (SymmetricFunction.omega F) (eq_sum_hlQ_of_degree ht hω)
  rw [SymmetricFunction.omega_omega, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun ν _ ↦ ?_)
  have hinner := deformedInner_omega t f (hlB F t ν)
  rw [omega_hlB] at hinner
  rw [map_smul, omega_hlQ, hinner]

private theorem plethysticMapInv_of_apply_eq_zero {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {m d : ℕ} (hdm : d ≠ m)
    (f : stableSymmetricSubmodule F m) :
    plethysticMapInv F ht (DirectSum.of _ m f) d = 0 := by
  refine (nondegenerate_stableHallInner (R := F) (n := d)).1 _ fun g ↦ ?_
  rw [← TauCeti.stableHallInnerDeformed_plethysticScale_left
    (fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1), ← plethysticMap_apply_degree,
    plethysticMap_plethysticMapInv, DirectSum.of_eq_of_ne _ _ _ hdm, map_zero,
    LinearMap.zero_apply]

/-- `symAdjoint` of degree `m` on degree `N` is supported in degree `N - m` (and vanishes for
`d + m ≠ N`). -/
theorem symAdjoint_of_of_apply_eq_zero {R : Type*} [CommRing R] {m N d : ℕ} (hd : d + m ≠ N)
    (f : stableSymmetricSubmodule R m) (g : stableSymmetricSubmodule R N) :
    symAdjoint R (DirectSum.of _ m f) (DirectSum.of _ N g) d = 0 := by
  refine (nondegenerate_stableHallInner (R := R) (n := d)).1 _ fun h ↦ ?_
  rw [← SymmetricFunction.hallInner_of_right, hallInner_symAdjoint, DirectSum.of_mul_of,
    SymmetricFunction.hallInner_of_ne (by omega)]

/-- Skew function `Q_{λ/μ}` vanishes outside homogeneous degree `n - m`
(and vanishes if `n < m`). -/
theorem hlSkewQ_component_eq_zero {n m d : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (hd : d + m ≠ n)
    (lam : n.Partition) (μ : m.Partition) :
    hlSkewQ F t ht lam μ d = 0 := by
  rw [hlSkewQ_def, DirectSum.smul_apply, deformedAdjoint_apply, hlQ_eq_of t lam, hlQ_eq_of t μ]
  have hinv : plethysticMapInv F ht (DirectSum.of _ m (hlQ F t μ m)) =
      DirectSum.of _ m (plethysticMapInv F ht (DirectSum.of _ m (hlQ F t μ m)) m) := by
    refine DirectSum.ext fun r ↦ ?_
    obtain rfl | hrm := eq_or_ne r m
    · simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hrm, plethysticMapInv_of_apply_eq_zero ht hrm]
  rw [hinv, symAdjoint_of_of_apply_eq_zero hd, smul_zero]

/-- Dual skew function `B_{λ/μ}` vanishes outside homogeneous degree `n - m`. -/
theorem hlSkewB_component_eq_zero {n m d : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (hd : d + m ≠ n)
    (lam : n.Partition) (μ : m.Partition) :
    hlSkewB F t ht lam μ d = 0 := by
  rw [← omega_hlSkewQ, SymmetricFunction.omega_apply_degree,
    hlSkewQ_component_eq_zero ht hd lam μ, map_zero]

/-- `Q_{λ/μ} = 0` whenever `|λ| < |μ|`. -/
theorem hlSkewQ_eq_zero_of_lt {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (hnm : n < m)
    (lam : n.Partition) (μ : m.Partition) :
    hlSkewQ F t ht lam μ = 0 :=
  DirectSum.ext fun d ↦ hlSkewQ_component_eq_zero ht (by omega) lam μ

/-- `B_{λ/μ} = 0` whenever `|λ| < |μ|`. -/
theorem hlSkewB_eq_zero_of_lt {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (hnm : n < m)
    (lam : n.Partition) (μ : m.Partition) :
    hlSkewB F t ht lam μ = 0 :=
  DirectSum.ext fun d ↦ hlSkewB_component_eq_zero ht (by omega) lam μ

/-- `Q`-basis expansion of `Q_{λ/μ}` for `|μ| ≤ |λ|`. -/
theorem hlSkewQ_eq_sum_of_le {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (hmn : m ≤ n)
    (lam : n.Partition) (μ : m.Partition) :
    hlSkewQ F t ht lam μ = ∑ ν : (n - m).Partition,
      ((hlC t μ * hlC t ν)⁻¹ *
        deformedInner F t (hlQ F t lam) (hlQ F t μ * hlQ F t ν)) • hlQ F t ν := by
  rw [eq_sum_hlQ_of_degree (n := n - m)
    (fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1)
    (fun d hd ↦ hlSkewQ_component_eq_zero ht (by omega) lam μ)]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [deformedInner_hlSkewQ ht lam μ ν, ← mul_assoc, ← mul_inv, mul_comm (hlC t μ)]

/-- `B`-basis expansion of `B_{λ/μ}` for `|μ| ≤ |λ|`. -/
theorem hlSkewB_eq_sum_of_le {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (hmn : m ≤ n)
    (lam : n.Partition) (μ : m.Partition) :
    hlSkewB F t ht lam μ = ∑ ν : (n - m).Partition,
      ((hlC t μ * hlC t ν)⁻¹ *
        deformedInner F t (hlB F t lam) (hlB F t μ * hlB F t ν)) • hlB F t ν := by
  have h := congrArg (SymmetricFunction.omega F) (hlSkewQ_eq_sum_of_le ht hmn lam μ)
  rw [omega_hlSkewQ, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun ν _ ↦ ?_)
  have hinner := deformedInner_omega t (hlQ F t lam) (hlQ F t μ * hlQ F t ν)
  rw [map_mul, omega_hlQ, omega_hlQ, omega_hlQ] at hinner
  rw [map_smul, omega_hlQ, ← hinner]

/-- Full `Q`-basis expansion of `Q_{λ/μ}` across all partition sizes. -/
theorem hlSkewQ_eq_sum {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) (μ : m.Partition) :
    hlSkewQ F t ht lam μ = if m ≤ n then ∑ ν : (n - m).Partition,
      ((hlC t μ * hlC t ν)⁻¹ *
        deformedInner F t (hlQ F t lam) (hlQ F t μ * hlQ F t ν)) • hlQ F t ν else 0 := by
  by_cases h : m ≤ n
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
    exact hlSkewQ_eq_sum_of_le ht h lam μ
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    exact hlSkewQ_eq_zero_of_lt ht (not_le.mp h) lam μ

/-- Full `B`-basis expansion of `B_{λ/μ}` across all partition sizes. -/
theorem hlSkewB_eq_sum {n m : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) (μ : m.Partition) :
    hlSkewB F t ht lam μ = if m ≤ n then ∑ ν : (n - m).Partition,
      ((hlC t μ * hlC t ν)⁻¹ *
        deformedInner F t (hlB F t lam) (hlB F t μ * hlB F t ν)) • hlB F t ν else 0 := by
  by_cases h : m ≤ n
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
    exact hlSkewB_eq_sum_of_le ht h lam μ
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    exact hlSkewB_eq_zero_of_lt ht (not_le.mp h) lam μ

end FieldOrthogonality
end Orthogonality

/-! ### 2. Hopf duality, comultiplication, and plethystic identities -/

section HopfDuality

/-- Product deformed Hall inner product `(x₁ ⊗ y₁, x₂ ⊗ y₂)_t = (x₁, x₂)_t (y₁, y₂)_t`
on `BiSym F`. -/
noncomputable def biDeformedInner (F : Type*) [Field F] [CharZero F] (t : F) :
    BiSym F →ₗ[F] BiSym F →ₗ[F] F :=
  TensorProduct.lift
    { toFun := fun x₁ ↦
        { toFun := fun y₁ ↦
            TensorProduct.lift
              { toFun := fun x₂ ↦
                  { toFun := fun y₂ ↦
                      deformedInner F t x₁ x₂ * deformedInner F t y₁ y₂
                    map_add' := fun _ _ ↦ by simp [mul_add]
                    map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
                map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
                map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }
          map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp [mul_assoc] }

/-- Evaluation of `biDeformedInner` on pure tensors. -/
@[simp] theorem biDeformedInner_tmul (F : Type*) [Field F] [CharZero F] (t : F)
    (x₁ y₁ x₂ y₂ : SymmetricFunction F) :
    biDeformedInner F t (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) =
      deformedInner F t x₁ x₂ * deformedInner F t y₁ y₂ := by
  simp [biDeformedInner]

/-- Comultiplication of single-row `q_n(X; t)`: `Δ(q_n) = ∑_{a+b=n} q_a ⊗ q_b`. -/
theorem comul_qGen (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    Bialgebra.comulAlgHom R (SymmetricFunction R) (qGen R t n) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, qGen R t p.1 ⊗ₜ[R] qGen R t p.2 := by
  have h := congrArg (PowerSeries.coeff n)
    (map_plethysmAdd_alphaSeries (inlX R) (inrY R) t)
  rw [← addXY_eq_plethysmAdd, addXY_def, PowerSeries.coeff_map, coeff_alphaSeries,
    PowerSeries.coeff_mul] at h
  refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_alphaSeries, coeff_alphaSeries]
  exact inlX_mul_inrY (qGen R t p.1) (qGen R t p.2)

/-- Comultiplication of dual single-row `b_n(X; t)`: `Δ(b_n) = ∑_{a+b=n} b_a ⊗ b_b`. -/
theorem comul_bGen (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    Bialgebra.comulAlgHom R (SymmetricFunction R) (bGen R t n) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, bGen R t p.1 ⊗ₜ[R] bGen R t p.2 := by
  have h := congrArg (Algebra.TensorProduct.map (SymmetricFunction.omega R).toAlgHom
    (SymmetricFunction.omega R).toAlgHom) (comul_qGen R t n)
  rw [Bialgebra.comulAlgHom_apply, comul_omega, ← Bialgebra.comulAlgHom_apply,
    omega_qGen, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [Algebra.TensorProduct.map_tmul]
  change SymmetricFunction.omega R (qGen R t p.1) ⊗ₜ[R]
    SymmetricFunction.omega R (qGen R t p.2) = _
  rw [omega_qGen, omega_qGen]

/-- Graded plethystic scaling `plethysticMap R t` is a bialgebra coalgebra map. -/
theorem comul_plethysticMap (R : Type*) [CommRing R] (t : R) (x : SymmetricFunction R) :
    Bialgebra.comulAlgHom R (SymmetricFunction R) (plethysticMap R t x) =
      (Algebra.TensorProduct.map (plethysticMap R t) (plethysticMap R t))
        (Bialgebra.comulAlgHom R (SymmetricFunction R) x) :=
  DFunLike.congr_fun (SymmetricFunction.algHom_ext_hsymm
    (f := (Bialgebra.comulAlgHom R (SymmetricFunction R)).comp (plethysticMap R t))
    (g := (Algebra.TensorProduct.map (plethysticMap R t) (plethysticMap R t)).comp
      (Bialgebra.comulAlgHom R (SymmetricFunction R))) fun r ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, plethysticMap_of_stableHsymm, comul_qGen,
        Bialgebra.comulAlgHom_apply, comul_of_stableHsymm, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Algebra.TensorProduct.map_tmul, plethysticMap_of_stableHsymm,
        plethysticMap_of_stableHsymm]) x

/-- Inverse graded plethystic scaling commutes with comultiplication. -/
theorem comul_plethysticMapInv {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (x : SymmetricFunction F) :
    Bialgebra.comulAlgHom F (SymmetricFunction F) (plethysticMapInv F ht x) =
      (Algebra.TensorProduct.map (plethysticMapInv F ht) (plethysticMapInv F ht))
        (Bialgebra.comulAlgHom F (SymmetricFunction F) x) := by
  have h := congrArg (Algebra.TensorProduct.map (plethysticMapInv F ht) (plethysticMapInv F ht))
    (comul_plethysticMap F t (plethysticMapInv F ht x))
  rw [plethysticMap_plethysticMapInv] at h
  refine Eq.trans ?_ h.symm
  change (AlgHom.id F (BiSym F)) (Bialgebra.comulAlgHom F (SymmetricFunction F)
    (plethysticMapInv F ht x)) = _
  have hid : (plethysticMapInv F ht).comp (plethysticMap F t) =
      AlgHom.id F (SymmetricFunction F) :=
    AlgHom.ext fun y ↦ plethysticMapInv_plethysticMap ht y
  rw [← Algebra.TensorProduct.map_id, ← hid, Algebra.TensorProduct.map_comp, AlgHom.comp_apply]

private theorem biDeformedInner_plethysticMap_left {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (z w : BiSym F) :
    biDeformedInner F t
      ((Algebra.TensorProduct.map (plethysticMap F t) (plethysticMap F t)) z) w =
      biHallInner F z w := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
  | tmul x₁ y₁ =>
    induction w using TensorProduct.inductionOn with
    | add _ _ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    | tmul x₂ y₂ =>
      simp only [Algebra.TensorProduct.map_tmul, biDeformedInner_tmul, biHallInner_tmul,
        deformedInner_plethysticMap_left ht]

/-- **Hopf bialgebra duality** for the deformed Hall inner product:
`(f, g * h)_t = (Δ f, g ⊗ h)_t`. -/
theorem deformedInner_mul_eq_biDeformedInner_comul {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (f g h : SymmetricFunction F) :
    deformedInner F t f (g * h) =
      biDeformedInner F t (Bialgebra.comulAlgHom F (SymmetricFunction F) f) (g ⊗ₜ[F] h) := by
  rw [deformedInner_eq_hallInner_plethysticMapInv_left ht, hallInner_mul_eq_biHallInner_comul,
    ← biDeformedInner_plethysticMap_left ht, comul_plethysticMapInv ht,
    ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  have hid : (plethysticMap F t).comp (plethysticMapInv F ht) =
      AlgHom.id F (SymmetricFunction F) :=
    AlgHom.ext fun y ↦ plethysticMap_plethysticMapInv ht y
  rw [hid, Algebra.TensorProduct.map_id, AlgHom.id_apply]

private theorem biHallInner_biSchur_eq_biSchurCoeff {R : Type*} [CommRing R]
    {a b : ℕ} (ν : a.Partition) (μ : b.Partition) (z : BiSym R) :
    biHallInner R z (biSchur R ν μ) = biSchurCoeff R ν μ z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
  | tmul f g =>
    rw [biSchur_def, biHallInner_tmul, SymmetricFunction.hallInner_of_right,
      SymmetricFunction.hallInner_of_right, stableHallInner_stableSchur_right,
      stableHallInner_stableSchur_right, biSchurCoeff_tmul]

/-- Nondegeneracy of `biDeformedInner` against `{Q_ν ⊗ Q_μ}` on `BiSym F`. -/
theorem biDeformedInner_hlQ_ext {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {z : BiSym F}
    (hz : ∀ (a b : ℕ) (ν : a.Partition) (μ : b.Partition),
      biDeformedInner F t z (hlQ F t ν ⊗ₜ[F] hlQ F t μ) = 0) :
    z = 0 := by
  have hdeg : ∀ (a b : ℕ) (f : stableSymmetricSubmodule F a) (g : stableSymmetricSubmodule F b),
      biDeformedInner F t z (DirectSum.of _ a f ⊗ₜ[F] DirectSum.of _ b g) = 0 := by
    intro a b f g
    have hta : ∀ k ∈ Finset.Icc 1 a, 1 - t ^ k ≠ 0 := fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1
    have htb : ∀ k ∈ Finset.Icc 1 b, 1 - t ^ k ≠ 0 := fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1
    rw [← (hlQBasis F a hta).sum_repr f, ← (hlQBasis F b htb).sum_repr g,
      map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [DirectSum.of_smul, DirectSum.of_smul, hlQBasis_apply, hlQBasis_apply, ← hlQ_eq_of,
      ← hlQ_eq_of, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
      hz a b ν μ, smul_zero, smul_zero]
  let z' : BiSym F :=
    (Algebra.TensorProduct.map (plethysticMapInv F ht) (plethysticMapInv F ht)) z
  have hz_eq : z = (Algebra.TensorProduct.map (plethysticMap F t) (plethysticMap F t)) z' := by
    dsimp only [z']
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    have hid : (plethysticMap F t).comp (plethysticMapInv F ht) =
        AlgHom.id F (SymmetricFunction F) :=
      AlgHom.ext fun y ↦ plethysticMap_plethysticMapInv ht y
    rw [hid, Algebra.TensorProduct.map_id, AlgHom.id_apply]
  have hz'_zero : z' = 0 := ext_biSchurCoeff fun {a b} ν μ ↦ by
    rw [map_zero, ← biHallInner_biSchur_eq_biSchurCoeff ν μ z',
      ← biDeformedInner_plethysticMap_left ht, ← hz_eq, biSchur_def]
    exact hdeg a b (stableSchur F ν) (stableSchur F μ)
  rw [hz_eq, hz'_zero, map_zero]

/-- Comultiplication of `Q_λ`: `Δ(Q_λ) = ∑_μ Q_{λ/μ} ⊗ Q_μ` (`main.tex` L362). -/
theorem comul_hlQ {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) :
    Bialgebra.comulAlgHom F (SymmetricFunction F) (hlQ F t lam) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        hlSkewQ F t ht lam μ ⊗ₜ[F] hlQ F t μ := by
  apply sub_eq_zero.mp
  refine biDeformedInner_hlQ_ext ht fun a b ν μ ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    ← deformedInner_mul_eq_biDeformedInner_comul ht, mul_comm (hlQ F t ν),
    map_sum, LinearMap.sum_apply]
  by_cases hbn : b ≤ n
  · rw [Finset.sum_eq_single b]
    · rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single μ]
      · rw [biDeformedInner_tmul, deformedInner_hlQ ht μ μ,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_comm _ (hlC t μ),
          hlC_mul_deformedInner_hlSkewQ ht lam μ ν]
      · intro μ' _ hne
        have hne' : (⟨b, μ'⟩ : Σ d, d.Partition) ≠ ⟨b, μ⟩ :=
          fun h ↦ hne (Sigma.mk.inj_iff.mp h).2.eq
        rw [biDeformedInner_tmul, deformedInner_hlQ ht μ' μ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ μ) hmem
    · intro m _ hmb
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun μ' _ ↦ ?_
      have hne' : (⟨m, μ'⟩ : Σ d, d.Partition) ≠ ⟨b, μ⟩ :=
        fun h ↦ hmb (congrArg Sigma.fst h)
      rw [biDeformedInner_tmul, deformedInner_hlQ ht μ' μ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hbn)) hmem
  · have hnb : n < b := not_le.mp hbn
    have hlhs : deformedInner F t (hlQ F t lam) (hlQ F t μ * hlQ F t ν) = 0 := by
      rw [hlQ_eq_of t lam, hlQ_eq_of t μ, hlQ_eq_of t ν, DirectSum.of_mul_of,
        deformedInner_of_ne t (by omega)]
    rw [hlhs]
    refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun μ' _ ↦ ?_
    have hmb : m ≠ b := by have := Finset.mem_range.mp hm; omega
    have hne' : (⟨m, μ'⟩ : Σ d, d.Partition) ≠ ⟨b, μ⟩ :=
      fun h ↦ hmb (congrArg Sigma.fst h)
    rw [biDeformedInner_tmul, deformedInner_hlQ ht μ' μ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]

/-- Comultiplication of `B_λ`: `Δ(B_λ) = ∑_μ B_{λ/μ} ⊗ B_μ` (`main.tex` L363). -/
theorem comul_hlB {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) :
    Bialgebra.comulAlgHom F (SymmetricFunction F) (hlB F t lam) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        hlSkewB F t ht lam μ ⊗ₜ[F] hlB F t μ := by
  have h := congrArg (Algebra.TensorProduct.map (SymmetricFunction.omega F).toAlgHom
    (SymmetricFunction.omega F).toAlgHom) (comul_hlQ ht lam)
  rw [Bialgebra.comulAlgHom_apply, comul_omega, ← Bialgebra.comulAlgHom_apply,
    omega_hlQ, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Algebra.TensorProduct.map_tmul]
    change SymmetricFunction.omega F (hlSkewQ F t ht lam μ) ⊗ₜ[F]
      SymmetricFunction.omega F (hlQ F t μ) = _
    rw [omega_hlSkewQ, omega_hlQ]

/-- Alphabet-addition formula `Q_λ[X + Y] = ∑_μ Q_{λ/μ}[X] Q_μ[Y]` (`main.tex` L362). -/
theorem plethysmAdd_hlQ {F A : Type*} [Field F] [CharZero F] [CommRing A] [Algebra F A]
    (φ ψ : SymmetricFunction F →ₐ[F] A) {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) :
    SymmetricFunction.plethysmAdd φ ψ (hlQ F t lam) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        φ (hlSkewQ F t ht lam μ) * ψ (hlQ F t μ) := by
  rw [plethysmAdd_def, AlgHom.comp_apply, comul_hlQ ht lam, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- Alphabet-addition formula `B_λ[X + Y] = ∑_μ B_{λ/μ}[X] B_μ[Y]` (`main.tex` L363). -/
theorem plethysmAdd_hlB {F A : Type*} [Field F] [CharZero F] [CommRing A] [Algebra F A]
    (φ ψ : SymmetricFunction F →ₐ[F] A) {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) :
    SymmetricFunction.plethysmAdd φ ψ (hlB F t lam) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        φ (hlSkewB F t ht lam μ) * ψ (hlB F t μ) := by
  rw [plethysmAdd_def, AlgHom.comp_apply, comul_hlB ht lam, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- Single-variable evaluation `Q_μ[z]` vanishes when `μ` has more than one part, and equals
`q_n[z]` when `μ` has at most one part. -/
theorem evalZAlgHom_hlQ {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    evalZAlgHom R (hlQ R t μ) =
      if μ.parts.card ≤ 1 then evalZAlgHom R (qGen R t n) else 0 := by
  by_cases hcard : μ.parts.card ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcard h)]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hlQ_zero, map_one, Nat.cast_zero, qGen_zero, map_one]
    · have hne0 : μ.parts.card ≠ 0 := by
        intro hc
        have h0 : μ.parts = 0 := Multiset.card_eq_zero.mp hc
        have hsum := μ.parts_sum
        rw [h0, Multiset.sum_zero] at hsum
        exact hn hsum.symm
      have hc1 : μ.parts.card = 1 := by omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
      have han : a = n := by
        have hsum := μ.parts_sum
        rwa [ha, Multiset.sum_singleton] at hsum
      have hμ : μ = Nat.Partition.indiscrete n :=
        Nat.Partition.ext (ha.trans (by rw [han, Nat.Partition.indiscrete_parts hn]))
      rw [hμ, hlQ_indiscrete t hn]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcard)]
    have hlt : 1 < (ofPartition μ).colLen 0 := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact not_le.mp hcard
    rw [hlQ_eq_of_stableHallLittlewoodQ, evalZAlgHom_def, AlgHom.comp_apply,
      SymmetricFunction.specialization_of, TauCeti.stableHallLittlewoodQ_def, map_smul,
      Submodule.coe_smul, coe_stableSymmetricProj_stableHallLittlewoodP,
      TauCeti.hallLittlewoodP_eq_zero_of_lt_colLen R hlt t, smul_zero, map_zero]

/-- Skewing by the empty partition `∅ : (0 : ℕ).Partition` leaves `Q_λ` unchanged. -/
theorem hlSkewQ_zero_right {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) (μ : (0 : ℕ).Partition) :
    hlSkewQ F t ht lam μ = hlQ F t lam := by
  rw [hlSkewQ_def, hlC_zero, inv_one, one_smul, hlQ_zero, deformedAdjoint_one, LinearMap.id_apply]

/-- Skewing by the empty partition `∅ : (0 : ℕ).Partition` leaves `B_λ` unchanged. -/
theorem hlSkewB_zero_right {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) (μ : (0 : ℕ).Partition) :
    hlSkewB F t ht lam μ = hlB F t lam := by
  rw [← omega_hlSkewQ, hlSkewQ_zero_right ht lam μ, omega_hlQ]

/-- Single-variable shift expansion `Q_λ[X + z]` (`main.tex` L925). -/
theorem plethysticAddZ_hlQ {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (lam : n.Partition) :
    plethysticAddZ F (hlQ F t lam) =
      ∑ i ∈ Finset.range (n + 1),
        LaurentPolynomial.C (if i = 0 then hlQ F t lam
          else hlSkewQ F t ht lam (Nat.Partition.indiscrete i)) *
          evalZAlgHom F (qGen F t i) := by
  rw [plethysticAddZ_def, plethysmAdd_hlQ _ _ ht lam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have huniq : ∀ μ : (0 : ℕ).Partition, μ = default := fun μ ↦ Unique.eq_default μ
    rw [Finset.sum_eq_single default]
    · rw [laurentCAlgHom_apply, hlSkewQ_zero_right, evalZAlgHom_hlQ]
      have h0 : (default : (0 : ℕ).Partition).parts.card ≤ 1 := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), Nat.cast_zero]
    · intro μ _ hμ; exact absurd (huniq μ) hμ
    · intro hmem; exact absurd (Finset.mem_univ default) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete i)]
    · rw [laurentCAlgHom_apply, evalZAlgHom_hlQ]
      have h1 : (Nat.Partition.indiscrete i).parts.card ≤ 1 := by
        rw [Nat.Partition.indiscrete_parts hi]; simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    · intro μ _ hμ
      rw [evalZAlgHom_hlQ]
      have hgt : ¬ μ.parts.card ≤ 1 := by
        intro hle
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hc0 | hc1
        · have h0 : μ.parts = 0 := Multiset.card_eq_zero.mp hc0
          have hsum := μ.parts_sum
          rw [h0, Multiset.sum_zero] at hsum
          exact hi hsum.symm
        · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
          have hai : a = i := by
            have hsum := μ.parts_sum
            rwa [ha, Multiset.sum_singleton] at hsum
          exact hμ (Nat.Partition.ext (ha.trans (by rw [hai, Nat.Partition.indiscrete_parts hi])))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `hlQ R t μ` has degree bound at most `n`. -/
theorem symDegBound_hlQ {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    symDegBound (hlQ R t μ) ≤ n := by
  rw [hlQ_eq_of t μ]
  exact symDegBound_of n _

/-- `hlB R t μ` has degree bound at most `n`. -/
theorem symDegBound_hlB {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    symDegBound (hlB R t μ) ≤ n := by
  rw [hlB_eq_of t μ]
  exact symDegBound_of n _

/-- Graded degree bound for the Hall adjoint: `deg(f^{⊥_0} G) ≤ deg(G) - m`. -/
theorem symDegBound_symAdjoint_of_le {R : Type*} [CommRing R] {m : ℕ}
    (f : stableSymmetricSubmodule R m) (G : SymmetricFunction R) :
    symDegBound (symAdjoint R (DirectSum.of _ m f) G) ≤ symDegBound G - m := by
  classical
  refine symDegBound_le_of_forall fun d hd ↦ ?_
  have heq : symDegBound G = G.support.sup id := by rw [symDegBound_def]; congr 2
  rw [← DirectSum.sum_support_of G, map_sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun N hN ↦ ?_
  have hN_le : N ≤ symDegBound G := heq ▸ Finset.le_sup (f := id) hN
  exact symAdjoint_of_of_apply_eq_zero (by omega) f (G N)

private lemma laurentCoeff_sum {ι A : Type*} [Semiring A] (s : Finset ι)
    (f : ι → LaurentPolynomial A) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg₂ (· + ·) rfl ih

/-- Coefficients of `β_{-1/z}^⊥ G` vanish for positive powers of `z`. -/
theorem coeff_betaAdjointNegInvZ_eq_zero_of_pos {F : Type*} [Field F]
    (G : SymmetricFunction F) {k : ℤ} (hk : 0 < k) :
    (betaAdjointNegInvZ F G).coeff k = 0 := by
  rw [betaAdjointNegInvZ_def, betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_apply,
    laurentCoeff_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]

/-- Coefficients of `β_{-1/z}^⊥ G` vanish below `-(deg G)`. -/
theorem coeff_betaAdjointNegInvZ_eq_zero_of_lt {F : Type*} [Field F]
    (G : SymmetricFunction F) {k : ℤ} (hk : k < -(symDegBound G : ℤ)) :
    (betaAdjointNegInvZ F G).coeff k = 0 := by
  rw [betaAdjointNegInvZ_def, betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_apply,
    laurentCoeff_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_le : m ≤ symDegBound G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]

/-- Every Laurent coefficient of `β_{-1/z}^⊥ G` has degree bound at most `symDegBound G`
(`main.tex` L923). -/
theorem symDegBound_betaAdjointNegInvZ_coeff_le {F : Type*} [Field F]
    (G : SymmetricFunction F) (k : ℤ) :
    symDegBound ((betaAdjointNegInvZ F G).coeff k) ≤ symDegBound G := by
  rw [betaAdjointNegInvZ_def, betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_apply,
    laurentCoeff_sum]
  by_cases hk : ∃ m ∈ Finset.range (symDegBound G + 1), k = -(m : ℤ)
  · rcases hk with ⟨m, hm, rfl⟩
    rw [Finset.sum_eq_single m]
    · rw [coeff_neg_T_neg_one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact (symDegBound_smul_le _ _).trans
        ((symDegBound_symAdjoint_of_le _ G).trans (Nat.sub_le _ _))
    · intro j _ hjm
      rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]
    · intro hmem; exact absurd hm hmem
  · push Not at hk
    have h0 : (∑ m ∈ Finset.range (symDegBound G + 1),
        (LaurentPolynomial.C (symAdjoint F (DirectSum.of _ m (stableEsymm F m)) G) *
          (-LaurentPolynomial.T (-1)) ^ m).coeff k) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (hk m hm))]
    rw [h0]
    exact (symDegBound_le_of_forall (N := 0) fun _ _ ↦ by simp).trans (Nat.zero_le _)

/-- Plethystic sign duality `Q_λ[-X] = (-1)^{|λ|} B_λ[X]` (`main.tex` L855). -/
theorem antipodeAlgEquiv_hlQ {R : Type*} [CommRing R] {n : ℕ} (t : R) (lam : n.Partition) :
    antipodeAlgEquiv R (hlQ R t lam) = (-1 : R) ^ n • hlB R t lam := by
  rw [hlQ_eq_of t lam, antipodeAlgEquiv_of, ← SymmetricFunction.omega_of,
    ← hlQ_eq_of t lam, omega_hlQ]

/-- Plethystic sign duality `B_λ[-X] = (-1)^{|λ|} Q_λ[X]` (`main.tex` L856). -/
theorem antipodeAlgEquiv_hlB {R : Type*} [CommRing R] {n : ℕ} (t : R) (lam : n.Partition) :
    antipodeAlgEquiv R (hlB R t lam) = (-1 : R) ^ n • hlQ R t lam := by
  rw [hlB_eq_of t lam, antipodeAlgEquiv_of, ← SymmetricFunction.omega_of,
    ← hlB_eq_of t lam, omega_hlB]

end HopfDuality

/-! ### 3. Key adjoint identities for Lemma 5.2 -/

section AdjointIdentities

/-- Commutation relation between `h_m^{⊥_0}` and the `t`-Bernstein operator `H_n`. -/
theorem qGen_adjoint_tBernsteinQ {R : Type*} [CommRing R] (t : R) (m : ℕ)
    (n : ℤ) (G : SymmetricFunction R) :
    symAdjoint R (DirectSum.of _ m (stableHsymm R m)) (tBernsteinQ R t n G) =
      tBernsteinQ R t n (symAdjoint R (DirectSum.of _ m (stableHsymm R m)) G) +
        (1 - t) • ∑ j ∈ Finset.range m,
          tBernsteinQ R t (n - m + j) (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G) := by
  let hG := symAdjoint R (DirectSum.of _ m (stableHsymm R m)) G
  have hbd_m : symDegBound hG ≤ symDegBound G :=
    (symDegBound_symAdjoint_of_le _ G).trans (Nat.sub_le _ _)
  have hbd_j : ∀ j : ℕ, symDegBound (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G) ≤
      symDegBound G := fun j ↦
    (symDegBound_symAdjoint_of_le _ G).trans (Nat.sub_le _ _)
  let φ (k : ℤ) (i : ℕ) (x : SymmetricFunction R) : SymmetricFunction R :=
    (-1 : R) ^ i • (qGen R t (k + i) * x)
  have hφ0 (k : ℤ) (i : ℕ) : φ k i 0 = 0 := by simp [φ]
  rw [tBernsteinQ_def, alternatingVertexLinearMap_apply, map_sum]
  have hmain : (∑ i ∈ Finset.range (symDegBound G + 1),
      symAdjoint R (DirectSum.of _ m (stableHsymm R m))
        ((-1 : R) ^ i • (qGen R t (n + i) *
          symAdjoint R (DirectSum.of _ i (stableEsymm R i)) G))) =
      (∑ i ∈ Finset.range (symDegBound G + 1),
        (-1 : R) ^ i • (qGen R t (n + i) *
          symAdjoint R (DirectSum.of _ i (stableEsymm R i)) hG)) +
      (1 - t) • ∑ j ∈ Finset.range m,
        ∑ i ∈ Finset.range (symDegBound G + 1),
          (-1 : R) ^ i • (qGen R t (n - m + j + i) *
            symAdjoint R (DirectSum.of _ i (stableEsymm R i))
              (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G)) := by
    have hterm (i : ℕ) :
        symAdjoint R (DirectSum.of _ m (stableHsymm R m))
          ((-1 : R) ^ i • (qGen R t (n + i) *
            symAdjoint R (DirectSum.of _ i (stableEsymm R i)) G)) =
          (-1 : R) ^ i • (qGen R t (n + i) *
            symAdjoint R (DirectSum.of _ i (stableEsymm R i)) hG) +
          ∑ j ∈ Finset.range m, (1 - t) • ((-1 : R) ^ i • (qGen R t (n - m + j + i) *
            symAdjoint R (DirectSum.of _ i (stableEsymm R i))
              (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G))) := by
      rw [map_smul, symAdjoint_of_stableHsymm_mul, Finset.smul_sum,
        ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Nat.sub_self, add_comm]
      dsimp only [Prod.swap]
      congr 1
      · rw [symAdjoint_of_stableHsymm_qGen, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ← LinearMap.comp_apply, symAdjoint_comm, LinearMap.comp_apply]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hne : m - j ≠ 0 := by omega
        rw [symAdjoint_of_stableHsymm_qGen, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ← LinearMap.comp_apply, symAdjoint_comm, LinearMap.comp_apply, smul_mul_assoc,
          smul_comm ((-1 : R) ^ i) (1 - t)]
        refine congrArg (fun z : ℤ ↦ (1 - t) • ((-1 : R) ^ i • (qGen R t z *
          symAdjoint R (DirectSum.of _ i (stableEsymm R i))
            (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G)))) ?_
        rw [Nat.cast_sub hjm.le]
        ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm
  rw [hmain]
  refine congrArg₂ (· + ·) ?_ (congrArg ((1 - t) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  · rw [alternatingVertexLinearMap_apply]
    exact (sum_symAdjoint_of_eq_of_le hG (stableEsymm R) (φ n) (hφ0 n) hbd_m).symm
  · rw [tBernsteinQ_def, alternatingVertexLinearMap_apply]
    exact (sum_symAdjoint_of_eq_of_le
      (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G) (stableEsymm R)
      (φ (n - m + j)) (hφ0 (n - m + j)) (hbd_j j)).symm

/-- Deformed-adjoint version of `qGen_adjoint_tBernsteinQ`. -/
theorem deformedAdjoint_qGen_tBernsteinQ {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (m : ℕ) (n : ℤ)
    (G : SymmetricFunction F) :
    deformedAdjoint F t ht (qGen F t m) (tBernsteinQ F t n G) =
      tBernsteinQ F t n (deformedAdjoint F t ht (qGen F t m) G) +
        (1 - t) • ∑ j ∈ Finset.range m,
          tBernsteinQ F t (n - m + j) (deformedAdjoint F t ht (qGen F t j) G) := by
  simp_rw [deformedAdjoint_qGen]
  exact qGen_adjoint_tBernsteinQ t m n G

/-- Telescoping resolution identity `∑_{j=0}^N H_{k+j} h_j^{⊥_0}(G) = q_k G` for `deg G ≤ N`. -/
theorem sum_tBernsteinQ_qGen_adjoint {R : Type*} [CommRing R] (t : R) (k : ℤ)
    (G : SymmetricFunction R) {N : ℕ} (hN : symDegBound G ≤ N) :
    (∑ j ∈ Finset.range (N + 1),
      tBernsteinQ R t (k + j) (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G)) =
      qGen R t k * G := by
  let φ (j : ℕ) (i : ℕ) (x : SymmetricFunction R) : SymmetricFunction R :=
    (-1 : R) ^ i • (qGen R t (k + j + i) * x)
  have hbd_j : ∀ j : ℕ, symDegBound (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G) ≤ N :=
    fun j ↦ (symDegBound_symAdjoint_of_le _ G).trans ((Nat.sub_le _ _).trans hN)
  have hexp : (∑ j ∈ Finset.range (N + 1),
      tBernsteinQ R t (k + j) (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G)) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
        (-1 : R) ^ i • (qGen R t (k + j + i) *
          symAdjoint R (DirectSum.of _ i (stableEsymm R i))
            (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [tBernsteinQ_def, alternatingVertexLinearMap_apply]
    exact sum_symAdjoint_of_eq_of_le
      (symAdjoint R (DirectSum.of _ j (stableHsymm R j)) G) (stableEsymm R)
      (φ j) (fun _ ↦ by simp [φ]) (hbd_j j)
  rw [hexp, ← Finset.sum_product']
  let S := (Finset.range (2 * N + 1)).sigma (fun r ↦ Finset.HasAntidiagonal.antidiagonal r)
  let P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let emb : ℕ × ℕ ↪ Σ _ : ℕ, ℕ × ℕ := ⟨fun p ↦ ⟨p.1 + p.2, p⟩, fun _ _ h ↦ by injection h⟩
  have hmap : P.map emb ⊆ S := fun ⟨r, j, i⟩ hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨⟨j', i'⟩, hij, h⟩
    cases h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  have hreidx : (∑ p ∈ P,
      (-1 : R) ^ p.2 • (qGen R t (k + p.1 + p.2) *
        symAdjoint R (DirectSum.of _ p.2 (stableEsymm R p.2))
          (symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G))) =
      ∑ r ∈ Finset.range (2 * N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
        (-1 : R) ^ p.2 • (qGen R t (k + p.1 + p.2) *
          symAdjoint R (DirectSum.of _ p.2 (stableEsymm R p.2))
            (symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G)) := by
    let F_term : (Σ _ : ℕ, ℕ × ℕ) → SymmetricFunction R := fun x ↦
      (-1 : R) ^ x.2.2 • (qGen R t (k + x.2.1 + x.2.2) *
        symAdjoint R (DirectSum.of _ x.2.2 (stableEsymm R x.2.2))
          (symAdjoint R (DirectSum.of _ x.2.1 (stableHsymm R x.2.1)) G))
    change (∑ p ∈ P, F_term (emb p)) = ∑ r ∈ Finset.range (2 * N + 1),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, F_term ⟨r, p⟩
    rw [← Finset.sum_sigma]
    refine (Finset.sum_map P emb F_term).symm.trans
      (Finset.sum_subset (s₁ := P.map emb) (s₂ := S) hmap fun ⟨r, j, i⟩ hr hnp ↦ ?_)
    have hr_eq : j + i = r :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hr).2
    by_cases hj : j ≤ N
    · have hi : N < i := by
        by_contra hle
        exact hnp (Finset.mem_map.mpr ⟨(j, i),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩,
          by change (⟨j + i, (j, i)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨r, (j, i)⟩; rw [hr_eq]⟩)
      dsimp only [F_term]
      rw [← LinearMap.comp_apply, symAdjoint_comm, LinearMap.comp_apply,
        symAdjoint_of_eq_zero_of_degBound_lt G (lt_of_le_of_lt hN hi), map_zero, mul_zero,
        smul_zero]
    · dsimp only [F_term]
      rw [symAdjoint_of_eq_zero_of_degBound_lt G (lt_of_le_of_lt hN (not_le.mp hj)),
        map_zero, mul_zero, smul_zero]
  rw [hreidx, Finset.sum_eq_single 0]
  · simp [stableHsymm_zero, stableEsymm_zero, of_stableSymmetricOne]
  · intro r _ hr0
    have hinner : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
        (-1 : R) ^ p.2 • (qGen R t (k + p.1 + p.2) *
          symAdjoint R (DirectSum.of _ p.2 (stableEsymm R p.2))
            (symAdjoint R (DirectSum.of _ p.1 (stableHsymm R p.1)) G))) =
        qGen R t (k + r) * symAdjoint R
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (-1 : R) ^ p.2 •
            ((DirectSum.of _ p.1 (stableHsymm R p.1) : SymmetricFunction R) *
              DirectSum.of _ p.2 (stableEsymm R p.2))) G := by
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpr : (p.1 : ℤ) + (p.2 : ℤ) = (r : ℤ) := by
        exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [add_assoc k (p.1 : ℤ) (p.2 : ℤ), hpr, ← LinearMap.comp_apply, ← symAdjoint_mul,
        map_smul, LinearMap.smul_apply, mul_smul_comm]
    have hrel : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (-1 : R) ^ p.2 •
        ((DirectSum.of _ p.1 (stableHsymm R p.1) : SymmetricFunction R) *
          DirectSum.of _ p.2 (stableEsymm R p.2))) = 0 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hhe := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R r
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0)] at hhe
      refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) hhe
      dsimp only
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
      ring
    rw [hinner, hrel, map_zero, LinearMap.zero_apply, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem

/-- Deformed-adjoint version of `sum_tBernsteinQ_qGen_adjoint`. -/
theorem sum_tBernsteinQ_deformedAdjoint_qGen {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (k : ℤ) (G : SymmetricFunction F) {N : ℕ}
    (hN : symDegBound G ≤ N) :
    (∑ j ∈ Finset.range (N + 1),
      tBernsteinQ F t (k + j) (deformedAdjoint F t ht (qGen F t j) G)) =
      qGen F t k * G := by
  simp_rw [deformedAdjoint_qGen]
  exact sum_tBernsteinQ_qGen_adjoint t k G hN

/-- **Disconnected skew-partition separation** (`main.tex` L884–887):
`Q_{(n, λ)/(n - k)} = q_k Q_λ` whenever `k ≥ 0` and `n > λ₁ + k`. -/
theorem hlSkewQ_partitionCons_sub {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {d : ℕ} (lam : d.Partition) (k : ℕ) {n : ℤ}
    (hn : (partitionFirstPart lam + k : ℤ) < n) :
    hlSkewQ F t ht (partitionCons n.toNat lam (by omega))
      (Nat.Partition.indiscrete (n.toNat - k)) = qGen F t k * hlQ F t lam := by
  have hn_nonneg : 0 ≤ n := by omega
  let m := n.toNat - k
  have hm_pos : 0 < m := by omega
  have hm_gt : partitionFirstPart lam < m := by omega
  have hcons : hlQ F t (partitionCons n.toNat lam (by omega)) =
      tBernsteinQ F t n (hlQ F t lam) := by
    rw [hlQ_def, partitionToIntList_partitionCons (by omega) lam (by omega),
      Int.toNat_of_nonneg hn_nonneg, ← tBernsteinQ_hlQComp, ← hlQ_def]
  have hvanish : deformedAdjoint F t ht (qGen F t m) (hlQ F t lam) = 0 := by
    rw [hlQ_eq_of_stableHallLittlewoodQ]
    exact qGen_adjoint_stableHallLittlewoodQ_eq_zero_of_gt ht hm_gt
  have hadj := deformedAdjoint_qGen_tBernsteinQ ht m n (hlQ F t lam)
  rw [← hcons, qGen_adjoint_hlQ_pos ht hm_pos, hvanish, map_zero, zero_add] at hadj
  let N := max (m - 1) (symDegBound (hlQ F t lam))
  have hsum_eq : (∑ j ∈ Finset.range m,
      tBernsteinQ F t (n - m + j) (deformedAdjoint F t ht (qGen F t j) (hlQ F t lam))) =
      ∑ j ∈ Finset.range (N + 1),
        tBernsteinQ F t ((k : ℤ) + j) (deformedAdjoint F t ht (qGen F t j) (hlQ F t lam)) := by
    have hsub : Finset.range m ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by dsimp only [N]; omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnm : n - (m : ℤ) = (k : ℤ) := by
        dsimp only [m]
        rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg hn_nonneg]
        ring
      rw [hnm]
    · intro j _ hnj
      have hmj : m ≤ j := not_lt.mp (fun h ↦ hnj (Finset.mem_range.mpr h))
      have hj_gt : partitionFirstPart lam < j := lt_of_lt_of_le hm_gt hmj
      rw [hlQ_eq_of_stableHallLittlewoodQ,
        qGen_adjoint_stableHallLittlewoodQ_eq_zero_of_gt ht hj_gt, map_zero]
  rw [hsum_eq, sum_tBernsteinQ_deformedAdjoint_qGen ht (k : ℤ) (hlQ F t lam) (le_max_right _ _)]
    at hadj
  have h1t : 1 - t ≠ 0 := by simpa using ht 1 le_rfl
  exact smul_right_injective (SymmetricFunction F) h1t hadj

/-- Dual disconnected skew-partition separation: `B_{(n, λ)/(n - k)} = b_k B_λ`. -/
theorem hlSkewB_partitionCons_sub {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {d : ℕ} (lam : d.Partition) (k : ℕ) {n : ℤ}
    (hn : (partitionFirstPart lam + k : ℤ) < n) :
    hlSkewB F t ht (partitionCons n.toNat lam (by omega))
      (Nat.Partition.indiscrete (n.toNat - k)) = bGen F t k * hlB F t lam := by
  have h := congrArg (SymmetricFunction.omega F) (hlSkewQ_partitionCons_sub ht lam k hn)
  simpa [omega_hlSkewQ, omega_qGen, omega_hlQ] using h

end AdjointIdentities

end Papers.arxiv_2511_01114
