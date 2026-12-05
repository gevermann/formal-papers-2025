module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.FamilyT

import Mathlib.Tactic.Ring

/-!
# Parameter Normalization, Splitting, and Abelian Ideals in Family `𝒯_K`

Formalization of Propositions 2.1, 2.3, and Remark 2.2 (`prop:T_parameters`, `rem:split`,
`prop:ab_ideals`) of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory for evolution
algebras*, `arXiv:2507.01935v1`, building on `Papers.arxiv_2507_01935.FamilyT`.

## Main declarations

- **`prop_T_parameters`**: sharper canonical form with `λ_j ≠ 0` for
  all `j < k`.
- **`rem_split`**: every finite-dimensional algebra in `𝒯_K` splits over its
  annihilator `ann(E)`.
- **`prop_ab_ideals`**: every 1-dimensional abelian ideal either lies in
  `ann(E)` or is `J²` for a basic ideal `J ∈ 𝒯_K`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  -  (L231–239): `prop_T_parameters`.
  -  (L243–245): `rem_split`.
  -  (L248–254): `prop_ab_ideals`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

section ParameterNormalizationAndSplit

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma card_filter_lt_eq (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).card = k := by
  have hImg : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
  rw [← hImg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

private lemma tkMatrix_drop_zeros_basis_exists {n k m : ℕ} (hm2 : 2 ≤ m) (hmk : m < k)
    (hk : k ≤ n) (lam : Fin n → K) (hpos : ∀ j : Fin m, lam (Fin.castLE (by omega) j) ≠ 0)
    (hzero : ∀ j : Fin k, m ≤ j.val → lam (Fin.castLE hk j) = 0) :
    let lam' : Fin n → K := fun j ↦
      if j.val = 0 then 1
      else if j.val < m then lam j / lam ⟨0, by omega⟩
      else if j.val < k then 0
      else lam j / lam ⟨0, by omega⟩
    ∃ c : Module.Basis (Fin n) K (OfMatrix (tkMatrix k lam)),
      IsNaturalBasis c ∧ structureMatrix c = tkMatrix m lam' := by
  classical
  intro lam'
  let A := OfMatrix (tkMatrix k lam)
  let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  have hb := isNaturalBasis_stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  have hlam0 : lam ⟨0, by omega⟩ ≠ 0 := hpos ⟨0, by omega⟩
  let u_k : A := ∑ j : Fin n, if j.val < k then b j else 0
  let tail : A := ∑ j : Fin n, if m ≤ j.val ∧ j.val < k then b j else 0
  let f : Fin n → A := fun i ↦
    if i.val = 0 then (lam ⟨0, by omega⟩)⁻¹ • (b ⟨0, by omega⟩ + tail)
    else (lam ⟨0, by omega⟩)⁻¹ • b i
  have hf_eq : ∀ i : Fin n, f i = (lam ⟨0, by omega⟩)⁻¹ •
      (b i + if i.val = 0 then tail else 0) := fun i ↦ by
    dsimp only [f]
    split_ifs with h0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
    · rw [add_zero]
  have htail_ann : ∀ x : A, tail * x = 0 := fun x ↦ by
    have hmem : tail ∈ annihilator K A := by
      rw [mem_annihilator_iff_support_subset K A b hb]
      intro j hj
      have hj_mk : m ≤ j.val ∧ j.val < k := by
        by_contra hnot
        have hcoeff : b.repr tail j = 0 := by
          dsimp only [tail]
          rw [map_sum, Finset.sum_apply']
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          split_ifs with hr
          · have hrj : r ≠ j := fun heq ↦ hnot (heq ▸ hr)
            simp [hrj]
          · simp
        exact (mem_support_iff.mp hj) hcoeff
      have hlj : lam j = 0 := hzero ⟨j.val, hj_mk.2⟩ hj_mk.1
      rw [stdBasis_mul_self_tkMatrix, hlj, zero_smul]
    exact (mem_annihilator_iff.mp hmem x).1
  have htail_ann_r : ∀ x : A, x * tail = 0 := fun x ↦ by
    rw [hb.comm]
    exact htail_ann x
  let u_m : A := ∑ j : Fin n, if j.val < m then f j else 0
  have hum_eq : u_m = (lam ⟨0, by omega⟩)⁻¹ • u_k := by
    have hsum_tail : (∑ j : Fin n, if j.val < m then b j else 0) + tail = u_k := by
      dsimp only [tail, u_k]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : j.val < m
      · have h2 : j.val < k := by omega
        have h3 : ¬ (m ≤ j.val ∧ j.val < k) := by omega
        simp [h1, h2]
      · by_cases h2 : j.val < k
        · have h3 : m ≤ j.val ∧ j.val < k := ⟨Nat.le_of_not_lt h1, h2⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
    calc u_m
        = ∑ j : Fin n, if j.val < m then
            (lam ⟨0, by omega⟩)⁻¹ • (b j + if j.val = 0 then tail else 0) else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j.val < m <;> simp only [hj, ↓reduceIte, hf_eq j]
      _ = (lam ⟨0, by omega⟩)⁻¹ • ∑ j : Fin n,
            if j.val < m then (b j + if j.val = 0 then tail else 0) else 0 := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j.val < m <;> simp [hj]
      _ = (lam ⟨0, by omega⟩)⁻¹ • ((∑ j : Fin n, if j.val < m then b j else 0) +
            ∑ j : Fin n, if j.val < m then (if j.val = 0 then tail else 0) else 0) := by
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j.val < m <;> simp [hj]
      _ = (lam ⟨0, by omega⟩)⁻¹ • ((∑ j : Fin n, if j.val < m then b j else 0) + tail) := by
              congr 2
              rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp [show 0 < m by omega]
              · intro r _ hr
                have hr0 : r.val ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
                simp [hr0]
              · intro h0; exact absurd (Finset.mem_univ _) h0
      _ = (lam ⟨0, by omega⟩)⁻¹ • u_k := by rw [hsum_tail]
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff : ∀ r : Fin n,
        b.repr (∑ j : Fin n, c j • f j) r =
          (lam ⟨0, by omega⟩)⁻¹ * (c r + if m ≤ r.val ∧ r.val < k then c ⟨0, by omega⟩ else 0) :=
      fun r ↦ by
        simp_rw [hf_eq, smul_smul, map_sum, Finset.sum_apply', map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_add, Finsupp.coe_add, Pi.add_apply]
        have hr_tail : b.repr tail r = if m ≤ r.val ∧ r.val < k then 1 else 0 := by
          dsimp only [tail]
          rw [map_sum, Finset.sum_apply']
          rw [Finset.sum_eq_single r]
          · by_cases hr : m ≤ r.val ∧ r.val < k <;> simp [hr]
          · intro j _ hjr
            by_cases hj : m ≤ j.val ∧ j.val < k <;> simp [hj, Module.Basis.repr_self, hjr]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        have hpart1 : (∑ x : Fin n, c x * (lam ⟨0, by omega⟩)⁻¹ * b.repr (b x) r) =
            (lam ⟨0, by omega⟩)⁻¹ * c r := by
          rw [Finset.sum_eq_single r]
          · simp [mul_comm]
          · intro j _ hjr
            simp [Module.Basis.repr_self, hjr]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        have hpart2 : (∑ x : Fin n, c x * (lam ⟨0, by omega⟩)⁻¹ *
            b.repr (if x.val = 0 then tail else 0) r) =
            (lam ⟨0, by omega⟩)⁻¹ * (if m ≤ r.val ∧ r.val < k then c ⟨0, by omega⟩ else 0) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [↓reduceIte, hr_tail]
            split_ifs <;> simp [mul_comm]
          · intro j _ hj0
            have hj_val : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
            simp [hj_val]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hdist : ∀ x : Fin n, c x * (lam ⟨0, by omega⟩)⁻¹ *
            (b.repr (b x) r + b.repr (if x.val = 0 then tail else 0) r) =
            c x * (lam ⟨0, by omega⟩)⁻¹ * b.repr (b x) r +
            c x * (lam ⟨0, by omega⟩)⁻¹ * b.repr (if x.val = 0 then tail else 0) r := fun _ ↦
          mul_add _ _ _
        simp_rw [hdist, Finset.sum_add_distrib, hpart1, hpart2, mul_add]
    have hc0_eq : c ⟨0, by omega⟩ = 0 := by
      have h0 := hcoeff ⟨0, by omega⟩
      rw [hc, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      have hnot : ¬ (m ≤ (0 : ℕ) ∧ (0 : ℕ) < k) := by omega
      simp only [hnot, ↓reduceIte, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hlam0)
    have hi := hcoeff i
    rw [hc, map_zero, Finsupp.coe_zero, Pi.zero_apply, hc0_eq] at hi
    simp only [ite_self, add_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (inv_ne_zero hlam0)
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]
      have hsum_t : tail = ∑ j : Fin n,
          (if m ≤ j.val ∧ j.val < k then lam ⟨0, by omega⟩ • f j else 0) := by
        dsimp only [tail]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · have hj0 : j.val ≠ 0 := by omega
          simp [f, hj0, smul_smul, mul_inv_cancel₀ hlam0]
        · rfl
      have hmem_t : tail ∈ Submodule.span K (Set.range f) := by
        rw [hsum_t]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · exact Submodule.zero_mem _
      have hb0_eq : b ⟨0, by omega⟩ = lam ⟨0, by omega⟩ • f ⟨0, by omega⟩ - tail := by
        dsimp only [f]
        simp [smul_smul, mul_inv_cancel₀ hlam0]
      rw [hb0_eq]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)) hmem_t
    · have hbi_eq : b i = lam ⟨0, by omega⟩ • f i := by
        dsimp only [f]
        simp [hi, smul_smul, mul_inv_cancel₀ hlam0]
      rw [hbi_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let c : Module.Basis (Fin n) K A := Module.Basis.mk hli hsp
  have hc_apply : ∀ i : Fin n, c i = f i := fun i ↦ by simp [c]
  have hc_nat : IsNaturalBasis c := fun i j hij ↦ by
    rw [hc_apply i, hc_apply j]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · simp only [f, hi, hj, ↓reduceIte, smul_mul_smul_comm]
      rw [add_mul, htail_ann, add_zero, hb _ j fun h ↦ hj (congrArg Fin.val h).symm, smul_zero]
    · simp only [f, hi, hj, ↓reduceIte, smul_mul_smul_comm]
      rw [mul_add, htail_ann_r, add_zero, hb i _ fun h ↦ hi (congrArg Fin.val h), smul_zero]
    · simp only [f, hi, hj, ↓reduceIte, smul_mul_smul_comm]
      rw [hb i j hij, smul_zero]
  have hM : structureMatrix c = tkMatrix m lam' := by
    ext i j
    rw [structureMatrix_apply]
    have hci_sq : c i * c i = lam' i • u_m := by
      rw [hc_apply i, hum_eq]
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        simp only [f, lam', ↓reduceIte, one_smul]
        rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, htail_ann, htail_ann, htail_ann_r,
          add_zero, add_zero, add_zero, stdBasis_mul_self_tkMatrix]
        dsimp only [u_k]
        rw [smul_smul]
        congr 1
        field_simp [hlam0]
      · simp only [f, hi, ↓reduceIte, smul_mul_smul_comm]
        rw [stdBasis_mul_self_tkMatrix]
        dsimp only [u_k]
        rw [smul_smul]
        have hlam_eq : lam' i = lam i / lam ⟨0, by omega⟩ := by
          dsimp only [lam']
          simp only [hi, ↓reduceIte]
          split_ifs with him hik
          · rfl
          · have hmi : m ≤ (⟨i.val, hik⟩ : Fin k).val := by simpa using Nat.le_of_not_lt him
            have hzi : lam i = 0 := hzero ⟨i.val, hik⟩ hmi
            rw [hzi, zero_div]
          · rfl
        rw [hlam_eq, div_eq_mul_inv, smul_smul]
        congr 1
        ring
    rw [hci_sq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [u_m]
    simp_rw [← hc_apply]
    rw [map_sum, Finset.sum_apply']
    have hj_eval : ∀ r : Fin n, c.repr (if r.val < m then c r else 0) j =
        if r.val < m then if r = j then 1 else 0 else 0 := fun r ↦ by
      split_ifs with hr heq
      · simp [heq]
      · simp [Module.Basis.repr_self, heq]
      · simp
    simp_rw [hj_eval]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j.val < m <;> simp [hj, tkMatrix_apply]
    · intro r _ hrj
      by_cases hr : r.val < m <;> simp [hr, hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact ⟨c, hc_nat, hM⟩

private lemma tkMatrix_drop_zeros_equiv {n k m : ℕ} (hm2 : 2 ≤ m) (hmk : m < k) (hk : k ≤ n)
    (lam : Fin n → K) (hpos : ∀ j : Fin m, lam (Fin.castLE (by omega) j) ≠ 0)
    (hzero : ∀ j : Fin k, m ≤ j.val → lam (Fin.castLE hk j) = 0) :
    let lam' : Fin n → K := fun j ↦
      if j.val = 0 then 1
      else if j.val < m then lam j / lam ⟨0, by omega⟩
      else if j.val < k then 0
      else lam j / lam ⟨0, by omega⟩
    Nonempty (OfMatrix (tkMatrix k lam) ≃ₙₐ[K] OfMatrix (tkMatrix m lam')) := by
  intro lam'
  obtain ⟨c, hc_nat, hM⟩ := tkMatrix_drop_zeros_basis_exists hm2 hmk hk lam hpos hzero
  refine ⟨(equivOfMatrix c hc_nat).trans
    ({ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
       right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl,
       map_mul' := fun x y ↦ by
         funext r
         change ∑ i, structureMatrix c i r * (x i * y i) = ∑ i, tkMatrix m lam' i r * (x i * y i)
         rw [hM] } : OfMatrix (structureMatrix c) ≃ₙₐ[K] OfMatrix (tkMatrix m lam'))⟩

/-- **Proposition `prop:T_parameters`** (`frattini_evolution.tex:231-239`): every finite-dimensional
algebra `A ∈ 𝒯_K` is isomorphic to `E_k(λ_0, ..., λ_{n-1})` with `2 ≤ k ≤ n`, `∑_{j<k} λ_j = 0`,
and `λ_j ≠ 0` for all `j < k`. -/
theorem prop_T_parameters [FiniteDimensional K A] (h : IsFamilyT K A) :
    ∃ (n k : ℕ) (_hk2 : 2 ≤ k) (hk : k ≤ n) (lam : Fin n → K),
      (∑ j : Fin k, lam (Fin.castLE hk j) = 0) ∧
      (∀ j : Fin k, lam (Fin.castLE hk j) ≠ 0) ∧
      Nonempty (A ≃ₙₐ[K] OfMatrix (tkMatrix k lam)) := by
  classical
  obtain ⟨n, k, hk2, hk_le, lam₀, hsum₀, ⟨j₀, hj₀⟩, ⟨e₀⟩⟩ := cgot_prop2_5_classification h
  let posHead : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < k ∧ lam₀ i ≠ 0)
  let zeroHead : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < k ∧ lam₀ i = 0)
  let m : ℕ := posHead.card
  have hm_le_k : m ≤ k := by
    have hsub : posHead ⊆ Finset.univ.filter (fun i : Fin n ↦ i.val < k) :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    exact (Finset.card_le_card hsub).trans (card_filter_lt_eq n k hk_le).le
  have hm_ge1 : 1 ≤ m := Finset.card_pos.mpr
    ⟨Fin.castLE hk_le j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀.isLt, hj₀⟩⟩
  have hsum_pos : ∑ i ∈ posHead, lam₀ i = 0 := by
    have hsplit : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) = posHead ∪ zeroHead := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, posHead, zeroHead]
      tauto
    have hdisj : Disjoint posHead zeroHead := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
    have htot : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), lam₀ i = 0 := by
      rw [← hsum₀]
      refine (Finset.sum_nbij' (fun j : Fin k ↦ Fin.castLE hk_le j)
        (fun i : Fin n ↦ if hi : i.val < k then ⟨i.val, hi⟩ else ⟨0, by omega⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by ext; simp)
        (fun i hi ↦ by have hlt : i.val < k := (Finset.mem_filter.mp hi).2; ext; simp [hlt])
        (fun _ _ ↦ rfl)).symm
    rw [hsplit, Finset.sum_union hdisj] at htot
    have hz : ∑ i ∈ zeroHead, lam₀ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2.2
    simpa [hz] using htot
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hm1
    rw [ha, Finset.sum_singleton] at hsum_pos
    have ha_mem : a ∈ posHead := ha ▸ Finset.mem_singleton_self a
    exact (Finset.mem_filter.mp ha_mem).2.2 hsum_pos
  have hcard_zero : zeroHead.card = k - m := by
    have hsplit : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) = posHead ∪ zeroHead := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        posHead, zeroHead]; tauto
    have hdisj : Disjoint posHead zeroHead := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
    have hc := congrArg Finset.card hsplit
    rw [card_filter_lt_eq n k hk_le, Finset.card_union_of_disjoint hdisj] at hc
    change k = m + zeroHead.card at hc
    omega
  let eP : Fin m ≃ posHead := (Finset.equivFin posHead).symm
  let eZ : Fin (k - m) ≃ zeroHead :=
    (Fin.castOrderIso hcard_zero).symm.toEquiv.trans (Finset.equivFin zeroHead).symm
  let τ : Fin n ≃ Fin n :=
    { toFun := fun i ↦
        if hm : i.val < m then (eP ⟨i.val, hm⟩).1
        else if hk' : i.val < k then (eZ ⟨i.val - m, by omega⟩).1
        else i
      invFun := fun j ↦
        if hj : j.val < k then
          if hnz : lam₀ j = 0 then
            ⟨m + (eZ.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩).val, by omega⟩
          else
            ⟨(eP.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩).val, by omega⟩
        else j
      left_inv := fun i ↦ by
        by_cases hm : i.val < m
        · simp only [hm, ↓reduceDIte]
          have hmem := (Finset.mem_filter.mp (eP ⟨i.val, hm⟩).2).2
          simp only [hmem.1, hmem.2, ↓reduceDIte]
          ext; simp [eP.symm_apply_apply]
        · by_cases hk' : i.val < k
          · simp only [hm, hk', ↓reduceDIte]
            have hmem := (Finset.mem_filter.mp (eZ ⟨i.val - m, by omega⟩).2).2
            simp only [hmem.1, hmem.2, ↓reduceDIte]
            ext; simp [eZ.symm_apply_apply]; omega
          · simp only [hm, hk', ↓reduceDIte]
      right_inv := fun j ↦ by
        by_cases hj : j.val < k
        · by_cases hnz : lam₀ j = 0
          · let zj := eZ.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩
            simp only [hj, hnz, ↓reduceDIte]
            have hltZ := zj.isLt
            have h1 : ¬ (m + zj.val) < m := by omega
            have h2 : m + zj.val < k := by omega
            change (if hm : m + zj.val < m then _ else if hk' : m + zj.val < k then
              (eZ ⟨m + zj.val - m, _⟩).1 else _) = j
            simp only [h1, h2, ↓reduceDIte]
            have hsub : m + zj.val - m = zj.val := by omega
            simp only [hsub, Fin.eta]
            exact congrArg Subtype.val
              (eZ.apply_symm_apply ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩)
          · let pj := eP.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩
            simp only [hj, hnz, ↓reduceDIte]
            have hlt : pj.val < m := pj.isLt
            change (if hm : pj.val < m then (eP ⟨pj.val, _⟩).1 else _) = j
            simp only [hlt, ↓reduceDIte, Fin.eta]
            exact congrArg Subtype.val
              (eP.apply_symm_apply ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩)
        · simp only [hj, ↓reduceDIte]
          have h1 : ¬ j.val < m := by omega
          simp only [h1, ↓reduceDIte] }
  let lam₁ : Fin n → K := lam₀ ∘ τ
  have hτ_symm_lt : ∀ j : Fin n, (τ.symm j).val < k ↔ j.val < k := fun j ↦ by
    by_cases hj : j.val < k
    · simp only [hj, iff_true]
      by_cases hnz : lam₀ j = 0
      · simp only [τ, Equiv.coe_fn_symm_mk, hj, hnz, ↓reduceDIte]
        have hlt := (eZ.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩).isLt
        omega
      · simp only [τ, Equiv.coe_fn_symm_mk, hj, hnz, ↓reduceDIte]
        have hlt := (eP.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnz⟩⟩).isLt
        omega
    · simp only [hj, iff_false]
      have hτj : τ.symm j = j := by simp [τ, hj]
      rw [hτj]
      exact hj
  have hM_perm : tkMatrix k lam₀ = (tkMatrix k lam₁).submatrix τ.symm τ.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, tkMatrix_apply, lam₁, Function.comp_apply]
    by_cases hj : j.val < k
    · have hj' : (τ.symm j).val < k := (hτ_symm_lt j).mpr hj
      simp [hj, hj', Equiv.apply_symm_apply]
    · have hj' : ¬ (τ.symm j).val < k := fun h ↦ hj ((hτ_symm_lt j).mp h)
      simp [hj, hj']
  have he₁ : OfMatrix (tkMatrix k lam₀) ≃ₙₐ[K] OfMatrix (tkMatrix k lam₁) :=
    ({ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
       right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       map_mul' := fun x y ↦ by
         funext r
         change ∑ i, tkMatrix k lam₀ i r * (x i * y i) =
           ∑ i, (tkMatrix k lam₁).submatrix τ.symm τ.symm i r * (x i * y i)
         rw [hM_perm] } :
      OfMatrix (tkMatrix k lam₀) ≃ₙₐ[K]
        OfMatrix ((tkMatrix k lam₁).submatrix τ.symm τ.symm)).trans
      (ofMatrixReindexEquiv (tkMatrix k lam₁) τ).symm
  have hpos1 : ∀ j : Fin m, lam₁ (Fin.castLE (by omega) j) ≠ 0 := fun j ↦ by
    have hj : (Fin.castLE (by omega : m ≤ n) j).val < m := j.isLt
    have hτ : τ (Fin.castLE (by omega : m ≤ n) j) = (eP j).1 := by
      simp only [τ, Equiv.coe_fn_mk, hj, ↓reduceDIte]; rfl
    simp only [lam₁, Function.comp_apply, hτ]
    exact (Finset.mem_filter.mp (eP j).2).2.2
  have hzero1 : ∀ j : Fin k, m ≤ j.val → lam₁ (Fin.castLE hk_le j) = 0 := fun j hj ↦ by
    have h1 : ¬ (Fin.castLE hk_le j).val < m := by simp; omega
    have h2 : (Fin.castLE hk_le j).val < k := j.isLt
    have hτ : τ (Fin.castLE hk_le j) = (eZ ⟨j.val - m, by omega⟩).1 := by
      simp only [τ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]; rfl
    simp only [lam₁, Function.comp_apply, hτ]
    exact (Finset.mem_filter.mp (eZ ⟨j.val - m, by omega⟩).2).2.2
  have hsum1 : ∑ j : Fin m, lam₁ (Fin.castLE (by omega) j) = 0 := by
    rw [← hsum_pos]
    refine Finset.sum_nbij' (fun j : Fin m ↦ (eP j).1)
      (fun x ↦ if hx : x ∈ posHead then eP.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
      (fun j _ ↦ (eP j).2) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by simp [(eP j).2]) (fun x hx ↦ by simp [hx]) fun j _ ↦ ?_
    have hj : (Fin.castLE (by omega : m ≤ n) j).val < m := j.isLt
    have hτ : τ (Fin.castLE (by omega : m ≤ n) j) = (eP j).1 := by
      simp only [τ, Equiv.coe_fn_mk, hj, ↓reduceDIte]; rfl
    simp [lam₁, hτ]
  by_cases hmk : m = k
  · have hmat : tkMatrix k lam₁ = tkMatrix m lam₁ := by rw [hmk]
    have he_eq : OfMatrix (tkMatrix k lam₁) ≃ₙₐ[K] OfMatrix (tkMatrix m lam₁) :=
      { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        map_mul' := fun x y ↦ by
          funext r
          change ∑ i, tkMatrix k lam₁ i r * (x i * y i) = ∑ i, tkMatrix m lam₁ i r * (x i * y i)
          rw [hmat] }
    exact ⟨n, m, hm2, by omega, lam₁, hsum1, hpos1, ⟨e₀.trans (he₁.trans he_eq)⟩⟩
  · have hm_lt_k : m < k := lt_of_le_of_ne hm_le_k hmk
    obtain ⟨e₂⟩ := tkMatrix_drop_zeros_equiv hm2 hm_lt_k hk_le lam₁ hpos1 hzero1
    let lam' : Fin n → K := fun j ↦
      if j.val = 0 then 1
      else if j.val < m then lam₁ j / lam₁ ⟨0, by omega⟩
      else if j.val < k then 0
      else lam₁ j / lam₁ ⟨0, by omega⟩
    have hlam0 : lam₁ ⟨0, by omega⟩ ≠ 0 := hpos1 ⟨0, by omega⟩
    have hsum' : ∑ j : Fin m, lam' (Fin.castLE (by omega) j) = 0 := by
      have hterm : ∀ j : Fin m, lam' (Fin.castLE (by omega) j) =
          lam₁ (Fin.castLE (by omega) j) / lam₁ ⟨0, by omega⟩ := fun j ↦ by
        have hjlt : (Fin.castLE (by omega : m ≤ n) j).val < m := j.isLt
        by_cases h0 : (Fin.castLE (by omega : m ≤ n) j).val = 0
        · simp only [lam', h0, ↓reduceIte]
          have hj0 : (Fin.castLE (by omega : m ≤ n) j) = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj0, div_self hlam0]
        · simp only [lam', h0, hjlt, ↓reduceIte]
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, hsum1, zero_mul]
    have hpos' : ∀ j : Fin m, lam' (Fin.castLE (by omega) j) ≠ 0 := fun j ↦ by
      have hjlt : (Fin.castLE (by omega : m ≤ n) j).val < m := j.isLt
      by_cases h0 : (Fin.castLE (by omega : m ≤ n) j).val = 0
      · simp only [lam', h0, ↓reduceIte]
        exact one_ne_zero
      · simp only [lam', h0, hjlt, ↓reduceIte]
        exact div_ne_zero (hpos1 j) hlam0
    exact ⟨n, m, hm2, by omega, lam', hsum', hpos', ⟨e₀.trans (he₁.trans e₂)⟩⟩

/-- **Remark `rem:split`** (`frattini_evolution.tex:243-245`): every finite-dimensional evolution
algebra `A ∈ 𝒯_K` splits over its annihilator `ann(A)`. -/
theorem rem_split [FiniteDimensional K A] (h : IsFamilyT K A) :
    ∃ I : Ideal K A, IsCompl I.toSubmodule (annihilatorIdeal K A).toSubmodule := by
  classical
  obtain ⟨n, k, hk2, hk, lam, hsum, hpos, ⟨e⟩⟩ := prop_T_parameters h
  let B := OfMatrix (tkMatrix k lam)
  let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  have hb := isNaturalBasis_stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  let I₀ : Ideal K B :=
    Ideal.ofMulMem (Submodule.span K (b '' {i : Fin n | lam i ≠ 0}))
      (fun x y hy ↦ by
        rw [mem_span_image_iff_support_subset] at hy ⊢
        have hyx : y * x ∈ Submodule.span K (b '' {i : Fin n | lam i ≠ 0}) := by
          rw [hb.mul_eq_sum_support]
          refine Submodule.sum_mem _ fun i hi ↦ ?_
          have hli : lam i ≠ 0 := hy hi
          refine Submodule.smul_mem _ _ ?_
          rw [stdBasis_mul_self_tkMatrix]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
          split_ifs with hr
          · exact Submodule.subset_span ⟨r, hpos ⟨r.val, hr⟩, rfl⟩
          · exact Submodule.zero_mem _
        rw [(isNaturalBasis_stdBasis _).comm]
        exact (mem_span_image_iff_support_subset b _ (y * x)).mp hyx)
      (fun x hx y ↦ by
        rw [mem_span_image_iff_support_subset] at hx ⊢
        have hxy : x * y ∈ Submodule.span K (b '' {i : Fin n | lam i ≠ 0}) := by
          rw [hb.mul_eq_sum_support]
          refine Submodule.sum_mem _ fun i hi ↦ ?_
          have hli : lam i ≠ 0 := hx hi
          refine Submodule.smul_mem _ _ ?_
          rw [stdBasis_mul_self_tkMatrix]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
          split_ifs with hr
          · exact Submodule.subset_span ⟨r, hpos ⟨r.val, hr⟩, rfl⟩
          · exact Submodule.zero_mem _
        exact (mem_span_image_iff_support_subset b _ (x * y)).mp hxy)
  have hann_eq : (annihilatorIdeal K B).toSubmodule =
      Submodule.span K (b '' {i : Fin n | lam i = 0}) := by
    rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K B b hb]
    congr 1; ext _
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hnz
      have hbi : b i * b i ≠ 0 := fun h0 ↦ by
        have h0' : (b i * b i) ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
        rw [stdBasis_mul_self_tkMatrix, ofMatrix_smul_apply, ofMatrix_sum_apply] at h0'
        have hsum0 : (∑ x : Fin n, (if (x : ℕ) < k then b x else 0) ⟨0, by omega⟩) = 1 := by
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
          · simp [show 0 < k by omega, b, stdBasis_apply]
          · intro r _ hr
            by_cases hrk : r.val < k
            · simp [hrk, b, stdBasis_apply, hr.symm]
            · simp [hrk, ofMatrix_zero_apply]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        rw [hsum0, mul_one] at h0'
        exact hnz h0'
      exact hbi hi
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [stdBasis_mul_self_tkMatrix, hi, zero_smul], rfl⟩
  have hcompl_B : IsCompl I₀.toSubmodule (annihilatorIdeal K B).toSubmodule := by
    dsimp only [I₀]
    rw [Ideal.toSubmodule_ofMulMem, hann_eq]
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      change x ∈ Submodule.span K (b '' {i | lam i ≠ 0}) at hx1
      change x ∈ Submodule.span K (b '' {i | lam i = 0}) at hx2
      rw [mem_span_image_iff_support_subset] at hx1 hx2
      rw [Submodule.mem_bot, ← support_eq_empty_iff (b := b) (x := x),
        Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact (hx1 hi) (hx2 hi)
    · rw [codisjoint_iff, eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hli : lam i = 0
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hli, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hli, rfl⟩)
  let I : Ideal K A := I₀.comap (e : A →ₙₐ[K] B)
  refine ⟨I, ?_⟩
  let eL : A ≃ₗ[K] B := toLinearEquiv e
  have hI_map : I.toSubmodule = (I₀.toSubmodule).comap eL.toLinearMap := rfl
  have hann_map : (annihilatorIdeal K A).toSubmodule =
      (annihilatorIdeal K B).toSubmodule.comap eL.toLinearMap := by
    ext x
    simp only [toSubmodule_annihilatorIdeal, Submodule.mem_comap, mem_annihilator_iff,
      LinearEquiv.coe_coe]
    have heL : ∀ z : A, eL z = e z := fun _ ↦ rfl
    constructor
    · intro hx y
      obtain ⟨y', rfl⟩ := e.surjective y
      have h1 : e x * e y' = 0 := by rw [← map_mul e, (hx y').1, map_zero e]
      have h2 : e y' * e x = 0 := by rw [← map_mul e, (hx y').2, map_zero e]
      exact ⟨by simp only [heL]; exact h1, by simp only [heL]; exact h2⟩
    · intro hx y
      have h1 := (hx (e y)).1
      have h2 := (hx (e y)).2
      rw [heL, ← map_mul e] at h1 h2
      exact ⟨e.injective (h1.trans (map_zero e).symm),
        e.injective (h2.trans (map_zero e).symm)⟩
  rw [hI_map, hann_map]
  exact ((Submodule.orderIsoMapComap eL).symm.isCompl_iff).mp hcompl_B

/-- **Proposition `prop:ab_ideals`** (`frattini_evolution.tex:248-254`): in a finite-dimensional
evolution `K`-algebra `A` (`ringChar K ≠ 2` is not even needed here, valid over any field `K`),
every 1-dimensional abelian ideal `I` of `A` either lies in `ann(A)` or is the derived subalgebra
`J²` of a basic ideal `J` of `A` lying in `𝒯_K`. -/
theorem prop_ab_ideals [FiniteDimensional K A] {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (I : Ideal K A) (hdim1 : Module.finrank K I.toSubmodule = 1)
    (hIab : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) :
    I ≤ annihilatorIdeal K A ∨
      ∃ J : Ideal K A, IsBasicIdeal b J ∧ IsFamilyT K J ∧
        I.toSubmodule = (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) := by
  classical
  have hne : I.toSubmodule ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim1; omega
  obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspI : Submodule.span K ({u} : Set A) = I.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huI))
      (by rw [hdim1, finrank_span_singleton hu0])
  by_cases hu_ann : u ∈ annihilator K A
  · left
    intro x hx
    change x ∈ I.toSubmodule at hx
    rw [← hspI, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [mem_annihilatorIdeal_iff]
    exact mem_annihilator_iff.mp ((annihilator K A).smul_mem c hu_ann)
  · right
    rw [mem_annihilator_iff_support_subset K A b hb] at hu_ann
    push Not at hu_ann
    obtain ⟨k, hk_supp, hk_sq0⟩ := hu_ann
    have hu_in_span : u ∈ Submodule.span K (b '' (support b u : Set ι)) :=
      (mem_span_image_iff_support_subset b _ u).mpr fun _ h ↦ h
    let J : Ideal K A :=
      Ideal.ofMulMem (Submodule.span K (b '' (support b u : Set ι)))
        (fun x y hy ↦ by
          rw [mem_span_image_iff_support_subset] at hy ⊢
          have hyx : y * x ∈ Submodule.span K (b '' (support b u : Set ι)) := by
            have hyxI : y * x ∈ I := by
              rw [hb.mul_eq_sum_support]
              refine I.toSubmodule.sum_mem fun i hi ↦ I.toSubmodule.smul_mem _ ?_
              have hi_supp : i ∈ support b u := hy hi
              have hmui : b.repr u i ≠ 0 := mem_support_iff.mp hi_supp
              have hbi_mul : b.repr u i • (b i * b i) ∈ I :=
                hb.mul_basis_eq_smul_mul_self u i ▸ I.mul_mem_right huI (b i)
              exact (inv_smul_smul₀ hmui (b i * b i)) ▸ I.smul_mem (b.repr u i)⁻¹ hbi_mul
            have hyx_sub : y * x ∈ Submodule.span K ({u} : Set A) := hspI.symm ▸ hyxI
            rcases Submodule.mem_span_singleton.mp hyx_sub with ⟨c, hcu⟩
            exact hcu ▸ Submodule.smul_mem _ c hu_in_span
          rw [hb.comm]
          exact (mem_span_image_iff_support_subset b _ (y * x)).mp hyx)
        (fun x hx y ↦ by
          rw [mem_span_image_iff_support_subset] at hx ⊢
          have hxy : x * y ∈ Submodule.span K (b '' (support b u : Set ι)) := by
            have hxyI : x * y ∈ I := by
              rw [hb.mul_eq_sum_support]
              refine I.toSubmodule.sum_mem fun i hi ↦ I.toSubmodule.smul_mem _ ?_
              have hi_supp : i ∈ support b u := hx hi
              have hmui : b.repr u i ≠ 0 := mem_support_iff.mp hi_supp
              have hbi_mul : b.repr u i • (b i * b i) ∈ I :=
                hb.mul_basis_eq_smul_mul_self u i ▸ I.mul_mem_right huI (b i)
              exact (inv_smul_smul₀ hmui (b i * b i)) ▸ I.smul_mem (b.repr u i)⁻¹ hbi_mul
            have hxy_sub : x * y ∈ Submodule.span K ({u} : Set A) := hspI.symm ▸ hxyI
            rcases Submodule.mem_span_singleton.mp hxy_sub with ⟨c, hcu⟩
            exact hcu ▸ Submodule.smul_mem _ c hu_in_span
          exact (mem_span_image_iff_support_subset b _ (x * y)).mp hxy)
    have hJ_sub : J.toSubmodule = Submodule.span K (b '' (support b u : Set ι)) :=
      Ideal.toSubmodule_ofMulMem _ _ _
    have hJ_basic : IsBasicIdeal b J :=
      (isBasicIdeal_iff_eq_span_image b hb J).mpr ⟨(support b u : Set ι), hJ_sub⟩
    have huJ : u ∈ J := by
      rw [← Ideal.mem_toSubmodule, hJ_sub]
      exact hu_in_span
    have hbi_sq_mem : ∀ i ∈ support b u, ∃ c : K, b i * b i = c • u := fun i hi ↦ by
      have hmui : b.repr u i ≠ 0 := mem_support_iff.mp hi
      have hmem : b i * b i ∈ Submodule.span K ({u} : Set A) := by
        rw [hspI]
        have hbi_mul : b.repr u i • (b i * b i) ∈ I :=
          hb.mul_basis_eq_smul_mul_self u i ▸ I.mul_mem_right huI (b i)
        exact (inv_smul_smul₀ hmui (b i * b i)) ▸ I.smul_mem (b.repr u i)⁻¹ hbi_mul
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    obtain ⟨ck, hck⟩ := hbi_sq_mem k hk_supp
    have hck0 : ck ≠ 0 := fun h0 ↦ hk_sq0 (by rw [hck, h0, zero_smul])
    have hsqJ_eq : (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) = I.toSubmodule := by
      rw [← hspI]
      refine le_antisymm ?_ ?_
      · rw [Submodule.map_le_iff_le_comap, squareSubmodule_def, mulSubmodule_le_iff]
        rintro ⟨x, hxJ⟩ _ ⟨y, hyJ⟩ _
        change x * y ∈ Submodule.span K ({u} : Set A)
        rw [← Ideal.mem_toSubmodule, hJ_sub, mem_span_image_iff_support_subset] at hxJ hyJ
        rw [hb.mul_eq_sum_support]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        obtain ⟨ci, hci⟩ := hbi_sq_mem i (hxJ hi)
        rw [hci]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hbk_mem : b k ∈ J := by
          rw [← Ideal.mem_toSubmodule, hJ_sub]
          exact Submodule.subset_span ⟨k, hk_supp, rfl⟩
        have hmul_in_sq : (⟨b k, hbk_mem⟩ : J) * ⟨b k, hbk_mem⟩ ∈ squareSubmodule K J :=
          mul_mem_squareSubmodule _ _
        have hsub : Submodule.span K ({b k * b k} : Set A) ≤
            Submodule.map (Ideal.homToLinearMap J.subtype) (squareSubmodule K J) := by
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.mem_map.mpr ⟨⟨b k, hbk_mem⟩ * ⟨b k, hbk_mem⟩, hmul_in_sq, rfl⟩
        have hu_mem_span : u ∈ Submodule.span K ({b k * b k} : Set A) := by
          rw [hck]
          exact Submodule.mem_span_singleton.mpr ⟨ck⁻¹, by simp [smul_smul, hck0]⟩
        exact hsub hu_mem_span
    have hJ_ev : IsEvolutionAlgebra K J := by
      rw [isBasicIdeal_def] at hJ_basic
      rcases hJ_basic with ⟨s, c, hc_nat, _⟩
      exact ⟨s, c, hc_nat⟩
    have hJ_dim1 : Module.finrank K (squareSubmodule K J) = 1 := by
      have hfin_eq : Module.finrank K
          (Submodule.map (Ideal.homToLinearMap J.subtype) (squareSubmodule K J)) =
          Module.finrank K (squareSubmodule K J) :=
        Submodule.finrank_map_subtype_eq J.toSubmodule (squareSubmodule K J)
      rw [hsqJ_eq, hdim1] at hfin_eq
      exact hfin_eq.symm
    have hJ_solv : NonAssocAlgebra.IsSolvable K J := by
      refine ⟨2, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, eq_bot_iff,
        mulSubmodule_le_iff]
      intro x hx y hy
      have hx' : (x : A) ∈ (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) :=
        Submodule.mem_map.mpr ⟨x, hx, rfl⟩
      have hy' : (y : A) ∈ (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) :=
        Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [hsqJ_eq] at hx' hy'
      exact Subtype.ext (hIab x.1 hx' y.1 hy')
    have hJ_not_nilp : ¬ NonAssocAlgebra.IsNilpotent K J := by
      intro hnilp
      obtain ⟨m, hm1, hm⟩ := hnilp.isRightNilpotent
      have hbk_mem : b k ∈ J := by
        rw [← Ideal.mem_toSubmodule, hJ_sub]
        exact Submodule.subset_span ⟨k, hk_supp, rfl⟩
      let uJ : J := ⟨u, huJ⟩
      let bkJ : J := ⟨b k, hbk_mem⟩
      have hu_rp : ∀ r ≥ 1, uJ ∈ rightPower K J r := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ih =>
          rcases r with _ | r
          · rw [rightPower_one]; exact Submodule.mem_top
          · rw [rightPower_succ K J (by omega)]
            have hmul_val : (uJ * bkJ : J).1 = (b.repr u k * ck) • u := by
              change u * b k = (b.repr u k * ck) • u
              rw [hb.mul_basis_eq_smul_mul_self u k, hck, smul_smul]
            have hmul_eq : uJ * bkJ = (b.repr u k * ck) • uJ := Subtype.ext hmul_val
            have hc0 : b.repr u k * ck ≠ 0 := mul_ne_zero (mem_support_iff.mp hk_supp) hck0
            have hmem : (b.repr u k * ck) • uJ ∈ mulSubmodule K (rightPower K J (r + 1)) ⊤ :=
              hmul_eq ▸ mul_mem_mulSubmodule (ih (by omega)) Submodule.mem_top
            have hsmul := Submodule.smul_mem _ (b.repr u k * ck)⁻¹ hmem
            rw [inv_smul_smul₀ hc0] at hsmul
            exact hsmul
      have hbot := hu_rp m hm1
      rw [hm, Submodule.mem_bot] at hbot
      exact hu0 (congrArg Subtype.val hbot)
    exact ⟨J, hJ_basic, (isFamilyT_iff K ↥J).mpr ⟨hJ_ev, hJ_solv, hJ_not_nilp, hJ_dim1⟩,
      hsqJ_eq.symm⟩

end ParameterNormalizationAndSplit

end Papers.arxiv_2507_01935
