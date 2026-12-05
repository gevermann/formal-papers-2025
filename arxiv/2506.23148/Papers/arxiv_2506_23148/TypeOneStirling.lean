module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.TypeOneSymmetry

/-!
# Section 2 (Part 2): Kitaev–Liese Box Shading and Stirling Length-2 Distributions

Formalizes Theorems 2.2–2.3 and Lemma 2.5 of Lv and Zhang (`arXiv:2506.23148`):

- **Theorem 2.2 (`thm-KL-1`)**: Kitaev–Liese joint equidistribution of `(12, klBoxShading)` and
  `(21, klBoxShading)` for `klBoxShading = {(0, 0), (0, 1), (1, 0), (1, 1)}`.
- **Theorem 2.3 (`thm-box-all`)**: joint equidistribution and shared joint distribution of the
  four pairs `X^(1)_17`, `X^(1)_18`, `Y^(1)_17`, and `Y^(1)_18`.
- **Lemma 2.5 (`lem-pairs-17-36`)**: largest-element insertion recurrences and closed-form
  unsigned Stirling first-kind formulas for `H_{n, k, ℓ}` and `H_n(x, y)` on `innerX1 9`,
  `innerX1 13`, and `innerX1 17`.

Theorem 2.4 (`coro-pairs-17-36`) and Corollary 2.6 (pair Wilf-equivalence of `X^(1)_1..18` and
`Y^(1)_1..18`) are proved in `Papers.arxiv_2506_23148.TypeOneWilf`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Largest-element insertion on `Equiv.Perm` and length-2 recurrence infrastructure -/

private def insertMaxPerm {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' (Fin.last n)).symm)

private lemma insertMaxPerm_self {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertMaxPerm p σ p = Fin.last n := by
  simp [insertMaxPerm, finSuccEquiv'_at]

private lemma insertMaxPerm_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (j : Fin n) :
    insertMaxPerm p σ (p.succAbove j) = (σ j).castSucc := by
  simp [insertMaxPerm, finSuccEquiv'_succAbove]

private lemma insertMaxPerm_lt_last_of_ne {n : ℕ} {p t : Fin (n + 1)} (σ : Equiv.Perm (Fin n))
    (ht : t ≠ p) :
    insertMaxPerm p σ t < Fin.last n := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
  rw [insertMaxPerm_succAbove]
  exact Fin.castSucc_lt_last (σ j)

private lemma insertMaxPerm_bijective (n : ℕ) :
    Function.Bijective (fun x : Fin (n + 1) × Equiv.Perm (Fin n) ↦ insertMaxPerm x.1 x.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, σ₁⟩ ⟨p₂, σ₂⟩ h
    dsimp only at h
    have hp : p₁ = p₂ := by
      have h1 : insertMaxPerm p₁ σ₁ p₁ = Fin.last n := insertMaxPerm_self p₁ σ₁
      have h2 : insertMaxPerm p₂ σ₂ p₂ = Fin.last n := insertMaxPerm_self p₂ σ₂
      rw [h] at h1
      exact (insertMaxPerm p₂ σ₂).injective (h1.trans h2.symm)
    subst hp
    refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    have hj := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π (p₁.succAbove j)) h
    rw [insertMaxPerm_succAbove, insertMaxPerm_succAbove] at hj
    exact Fin.castSucc_injective n hj
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ]

private noncomputable def insertMaxEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ (insertMaxPerm_bijective n)

private lemma boxCoord_insertMaxPerm_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    {u' v' t' : Fin n} (huv : u' < v') :
    boxCoord {p.succAbove u', p.succAbove v'} (insertMaxPerm p σ) (p.succAbove t') =
      boxCoord {u', v'} σ t' := by
  have huv' : p.succAbove u' < p.succAbove v' := p.succAbove_lt_succAbove_iff.mpr huv
  rw [boxCoord_pair (insertMaxPerm p σ) huv', boxCoord_pair σ huv]
  simp only [p.succAbove_le_succAbove_iff, insertMaxPerm_succAbove]
  have hmin : ((σ t').castSucc ≤ min (σ u').castSucc (σ v').castSucc) ↔
      (σ t' ≤ min (σ u') (σ v')) := by
    rw [le_min_iff, le_min_iff, Fin.castSucc_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
  have hmax : ((σ t').castSucc ≤ max (σ u').castSucc (σ v').castSucc) ↔
      (σ t' ≤ max (σ u') (σ v')) := by
    rw [le_max_iff, le_max_iff, Fin.castSucc_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
  simp only [hmin, hmax]

private lemma boxCoord_insertMaxPerm_self_snd {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    {u' v' : Fin n} (huv : u' < v') :
    (boxCoord {p.succAbove u', p.succAbove v'} (insertMaxPerm p σ) p).2 = 2 := by
  have huv' : p.succAbove u' < p.succAbove v' := p.succAbove_lt_succAbove_iff.mpr huv
  rw [boxCoord_pair (insertMaxPerm p σ) huv']
  simp only [insertMaxPerm_self, insertMaxPerm_succAbove]
  have h1 : ¬ (Fin.last n ≤ min (σ u').castSucc (σ v').castSucc) :=
    not_le_of_gt (min_le_max.trans_lt (max_lt (Fin.castSucc_lt_last _) (Fin.castSucc_lt_last _)))
  have h2 : ¬ (Fin.last n ≤ max (σ u').castSucc (σ v').castSucc) :=
    not_le_of_gt (max_lt (Fin.castSucc_lt_last _) (Fin.castSucc_lt_last _))
  simp [h1, h2]

private lemma isOcc12_insertMaxPerm_succAbove_iff {n : ℕ} {S : Finset (ℕ × ℕ)}
    (hrow2 : (0, 2) ∉ S ∧ (1, 2) ∉ S ∧ (2, 2) ∉ S)
    (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (u' v' : Fin n) :
    IsOcc12 S (insertMaxPerm p σ) (p.succAbove u') (p.succAbove v') ↔ IsOcc12 S σ u' v' := by
  rw [isOcc12_def, isOcc12_def]
  simp only [p.succAbove_lt_succAbove_iff, insertMaxPerm_succAbove, Fin.castSucc_lt_castSucc_iff]
  refine and_congr_right fun huv ↦ and_congr_right fun _ ↦ ⟨fun hno t' htu htv ↦ ?_,
    fun hno t htu htv ↦ ?_⟩
  · rw [← boxCoord_insertMaxPerm_succAbove p σ huv]
    exact hno (p.succAbove t') (fun h ↦ htu (Fin.succAbove_right_injective h))
      (fun h ↦ htv (Fin.succAbove_right_injective h))
  · by_cases htp : t = p
    · subst htp
      have hsnd := boxCoord_insertMaxPerm_self_snd t σ huv
      have hfst : (boxCoord {t.succAbove u', t.succAbove v'} (insertMaxPerm t σ) t).1 ≤ 2 :=
        (boxCoord_fst_le_card _ _ _).trans ((Finset.card_insert_le _ _).trans (by simp))
      rcases hbox : boxCoord {t.succAbove u', t.succAbove v'} (insertMaxPerm t σ) t with ⟨x, y⟩
      rw [hbox] at hsnd hfst; dsimp at hsnd hfst; subst hsnd
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [hrow2]
    · obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq htp
      rw [boxCoord_insertMaxPerm_succAbove p σ huv]
      exact hno t' (fun h ↦ htu (h ▸ rfl)) (fun h ↦ htv (h ▸ rfl))

private lemma isOcc21_insertMaxPerm_succAbove_iff {n : ℕ} {S : Finset (ℕ × ℕ)}
    (hrow2 : (0, 2) ∉ S ∧ (1, 2) ∉ S ∧ (2, 2) ∉ S)
    (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (u' v' : Fin n) :
    IsOcc21 S (insertMaxPerm p σ) (p.succAbove u') (p.succAbove v') ↔ IsOcc21 S σ u' v' := by
  rw [isOcc21_def, isOcc21_def]
  simp only [p.succAbove_lt_succAbove_iff, insertMaxPerm_succAbove, Fin.castSucc_lt_castSucc_iff]
  refine and_congr_right fun huv ↦ and_congr_right fun _ ↦ ⟨fun hno t' htu htv ↦ ?_,
    fun hno t htu htv ↦ ?_⟩
  · rw [← boxCoord_insertMaxPerm_succAbove p σ huv]
    exact hno (p.succAbove t') (fun h ↦ htu (Fin.succAbove_right_injective h))
      (fun h ↦ htv (Fin.succAbove_right_injective h))
  · by_cases htp : t = p
    · subst htp
      have hsnd := boxCoord_insertMaxPerm_self_snd t σ huv
      have hfst : (boxCoord {t.succAbove u', t.succAbove v'} (insertMaxPerm t σ) t).1 ≤ 2 :=
        (boxCoord_fst_le_card _ _ _).trans ((Finset.card_insert_le _ _).trans (by simp))
      rcases hbox : boxCoord {t.succAbove u', t.succAbove v'} (insertMaxPerm t σ) t with ⟨x, y⟩
      rw [hbox] at hsnd hfst; dsimp at hsnd hfst; subst hsnd
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [hrow2]
    · obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq htp
      rw [boxCoord_insertMaxPerm_succAbove p σ huv]
      exact hno t' (fun h ↦ htu (h ▸ rfl)) (fun h ↦ htv (h ▸ rfl))

private lemma meshOccCount_pat12_insertMaxPerm_eq {m : ℕ} {S : Finset (ℕ × ℕ)}
    (hrow2 : (0, 2) ∉ S ∧ (1, 2) ∉ S ∧ (2, 2) ∉ S)
    (p p₁ u₀ : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1)))
    (hhit : ∀ u v : Fin (m + 2), (u = p ∨ v = p) →
      (IsOcc12 S (insertMaxPerm p σ) u v ↔ p = p₁ ∧ u = u₀ ∧ v = p)) :
    (insertMaxPerm p σ).meshCount (pat12 S) =
      σ.meshCount (pat12 S) + if p = p₁ then 1 else 0 := by
  rw [meshOccCount_pat12_eq_card, meshOccCount_pat12_eq_card]
  let A := occ12Finset S (insertMaxPerm p σ)
  have hpart : #A = #{q ∈ A | q.1 ≠ p ∧ q.2 ≠ p} + #{q ∈ A | ¬ (q.1 ≠ p ∧ q.2 ≠ p)} :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun q ↦ q.1 ≠ p ∧ q.2 ≠ p)).symm
  have haway : #{q ∈ A | q.1 ≠ p ∧ q.2 ≠ p} = #(occ12Finset S σ) := by
    symm
    refine Finset.card_bij (fun q _ ↦ (p.succAbove q.1, p.succAbove q.2))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨mem_occ12Finset.mpr
        ((isOcc12_insertMaxPerm_succAbove_iff hrow2 p σ q.1 q.2).mpr (mem_occ12Finset.mp hq)),
        p.succAbove_ne q.1, p.succAbove_ne q.2⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj h).1)
        (Fin.succAbove_right_injective (Prod.mk.inj h).2)) fun ⟨u, v⟩ hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hocc, hup, hvp⟩
    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hup
    obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hvp
    exact ⟨(u', v'), mem_occ12Finset.mpr
      ((isOcc12_insertMaxPerm_succAbove_iff hrow2 p σ u' v').mp (mem_occ12Finset.mp hocc)), rfl⟩
  have htouch : #{q ∈ A | ¬ (q.1 ≠ p ∧ q.2 ≠ p)} = if p = p₁ then 1 else 0 := by
    by_cases hp : p = p₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have heq : A.filter (fun q ↦ ¬ (q.1 ≠ p ∧ q.2 ≠ p)) = {(u₀, p)} := by
        ext ⟨u, v⟩
        simp only [A, Finset.mem_filter, mem_occ12Finset, Finset.mem_singleton, Prod.mk.injEq]
        have hor : ¬ (u ≠ p ∧ v ≠ p) ↔ (u = p ∨ v = p) := by tauto
        rw [hor]
        constructor
        · rintro ⟨hocc, huvp⟩
          have := (hhit u v huvp).mp hocc
          exact ⟨this.2.1, this.2.2⟩
        · rintro ⟨hu, hv⟩
          rw [hu, hv]
          exact ⟨(hhit u₀ p (Or.inr rfl)).mpr ⟨hp, rfl, rfl⟩, Or.inr rfl⟩
      rw [heq, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ hocc hnot
      have huvp : u = p ∨ v = p := by tauto
      exact hp ((hhit u v huvp).mp (mem_occ12Finset.mp hocc)).1
  change #A = _
  rw [hpart, haway, htouch]

private lemma meshOccCount_pat21_insertMaxPerm_eq {m : ℕ} {S : Finset (ℕ × ℕ)}
    (hrow2 : (0, 2) ∉ S ∧ (1, 2) ∉ S ∧ (2, 2) ∉ S)
    (p p₂ v₀ : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1)))
    (hhit : ∀ u v : Fin (m + 2), (u = p ∨ v = p) →
      (IsOcc21 S (insertMaxPerm p σ) u v ↔ p = p₂ ∧ u = p ∧ v = v₀)) :
    (insertMaxPerm p σ).meshCount (pat21 S) =
      σ.meshCount (pat21 S) + if p = p₂ then 1 else 0 := by
  rw [meshOccCount_pat21_eq_card, meshOccCount_pat21_eq_card]
  let A := occ21Finset S (insertMaxPerm p σ)
  have hpart : #A = #{q ∈ A | q.1 ≠ p ∧ q.2 ≠ p} + #{q ∈ A | ¬ (q.1 ≠ p ∧ q.2 ≠ p)} :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun q ↦ q.1 ≠ p ∧ q.2 ≠ p)).symm
  have haway : #{q ∈ A | q.1 ≠ p ∧ q.2 ≠ p} = #(occ21Finset S σ) := by
    symm
    refine Finset.card_bij (fun q _ ↦ (p.succAbove q.1, p.succAbove q.2))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨mem_occ21Finset.mpr
        ((isOcc21_insertMaxPerm_succAbove_iff hrow2 p σ q.1 q.2).mpr (mem_occ21Finset.mp hq)),
        p.succAbove_ne q.1, p.succAbove_ne q.2⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj h).1)
        (Fin.succAbove_right_injective (Prod.mk.inj h).2)) fun ⟨u, v⟩ hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hocc, hup, hvp⟩
    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hup
    obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hvp
    exact ⟨(u', v'), mem_occ21Finset.mpr
      ((isOcc21_insertMaxPerm_succAbove_iff hrow2 p σ u' v').mp (mem_occ21Finset.mp hocc)), rfl⟩
  have htouch : #{q ∈ A | ¬ (q.1 ≠ p ∧ q.2 ≠ p)} = if p = p₂ then 1 else 0 := by
    by_cases hp : p = p₂
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have heq : A.filter (fun q ↦ ¬ (q.1 ≠ p ∧ q.2 ≠ p)) = {(p, v₀)} := by
        ext ⟨u, v⟩
        simp only [A, Finset.mem_filter, mem_occ21Finset, Finset.mem_singleton, Prod.mk.injEq]
        have hor : ¬ (u ≠ p ∧ v ≠ p) ↔ (u = p ∨ v = p) := by tauto
        rw [hor]
        constructor
        · rintro ⟨hocc, huvp⟩
          have := (hhit u v huvp).mp hocc
          exact ⟨this.2.1, this.2.2⟩
        · rintro ⟨hu, hv⟩
          rw [hu, hv]
          exact ⟨(hhit p v₀ (Or.inl rfl)).mpr ⟨hp, rfl, rfl⟩, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ hocc hnot
      have huvp : u = p ∨ v = p := by tauto
      exact hp ((hhit u v huvp).mp (mem_occ21Finset.mp hocc)).1
  change #A = _
  rw [hpart, haway, htouch]

private lemma polyH_succ_succ_of_insertMax {m : ℕ} {S : Finset (ℕ × ℕ)}
    {p₁ p₂ : Fin (m + 2)} (hne : p₁ ≠ p₂)
    (h12 : ∀ p : Fin (m + 2), ∀ σ : Equiv.Perm (Fin (m + 1)),
      (insertMaxPerm p σ).meshCount (pat12 S) =
        σ.meshCount (pat12 S) + if p = p₁ then 1 else 0)
    (h21 : ∀ p : Fin (m + 2), ∀ σ : Equiv.Perm (Fin (m + 1)),
      (insertMaxPerm p σ).meshCount (pat21 S) =
        σ.meshCount (pat21 S) + if p = p₂ then 1 else 0) :
    polyH (m + 2) S =
      (MvPolynomial.C m + MvPolynomial.X 0 + MvPolynomial.X 1) * polyH (m + 1) S := by
  rw [polyH_def, polyH_def, jointDistPoly_def, jointDistPoly_def,
    ← (insertMaxEquiv (m + 1)).sum_comp, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let M : MvPolynomial (Fin 2) ℕ :=
    MvPolynomial.X (0 : Fin 2) ^ σ.meshCount (pat12 S) *
      MvPolynomial.X (1 : Fin 2) ^ σ.meshCount (pat21 S)
  have hterm : ∀ p : Fin (m + 2),
      MvPolynomial.X (0 : Fin 2) ^ (insertMaxEquiv (m + 1) (p, σ)).meshCount (pat12 S) *
        MvPolynomial.X (1 : Fin 2) ^ (insertMaxEquiv (m + 1) (p, σ)).meshCount (pat21 S) =
      (if p = p₁ then MvPolynomial.X 0 else if p = p₂ then MvPolynomial.X 1 else 1) * M := by
    intro p
    change MvPolynomial.X (0 : Fin 2) ^ (insertMaxPerm p σ).meshCount (pat12 S) *
      MvPolynomial.X (1 : Fin 2) ^ (insertMaxPerm p σ).meshCount (pat21 S) = _
    rw [h12 p σ, h21 p σ]
    by_cases hp1 : p = p₁
    · subst hp1
      simp only [↓reduceIte, hne, pow_add, pow_one, M]; ring
    · by_cases hp2 : p = p₂
      · subst hp2
        simp only [hp1, ↓reduceIte, pow_add, pow_one, add_zero, M]; ring
      · simp only [hp1, hp2, ↓reduceIte, add_zero, one_mul, M]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  have huniv : (Finset.univ : Finset (Fin (m + 2))) =
      insert p₁ (insert p₂ ((Finset.univ.erase p₁).erase p₂)) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    tauto
  have hp1_not : p₁ ∉ insert p₂ ((Finset.univ.erase p₁).erase p₂) := by
    simp [hne]
  have hp2_not : p₂ ∉ (Finset.univ.erase p₁).erase p₂ := by simp
  rw [huniv, Finset.sum_insert hp1_not, Finset.sum_insert hp2_not]
  have hrest : ∑ p ∈ (Finset.univ.erase p₁).erase p₂,
      (if p = p₁ then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ)
       else if p = p₂ then MvPolynomial.X 1 else 1) = MvPolynomial.C m := by
    have hcongr : ∑ p ∈ (Finset.univ.erase p₁).erase p₂,
        (if p = p₁ then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ)
         else if p = p₂ then MvPolynomial.X 1 else 1) =
        ∑ _p ∈ (Finset.univ.erase p₁).erase p₂, (1 : MvPolynomial (Fin 2) ℕ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_erase] at hp
      simp [hp.1, hp.2.1]
    have hcard : ((Finset.univ : Finset (Fin (m + 2))).erase p₁ |>.erase p₂).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcongr, Finset.sum_const, hcard, nsmul_one, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  simp only [↓reduceIte, hne.symm, hrest]
  ring

private lemma boxCoord_snd_lt_two_of_mem_insertMaxPerm {m : ℕ} {p u v t : Fin (m + 2)}
    (σ : Equiv.Perm (Fin (m + 1))) (huv : u < v) (hp : u = p ∨ v = p)
    (htu : t ≠ u) (htv : t ≠ v) :
    (boxCoord {u, v} (insertMaxPerm p σ) t).2 < 2 := by
  have htp : t ≠ p := by rcases hp with rfl | rfl <;> assumption
  have htlt : insertMaxPerm p σ t < max (insertMaxPerm p σ u) (insertMaxPerm p σ v) := by
    rcases hp with rfl | rfl
    · exact (insertMaxPerm_lt_last_of_ne σ htp).trans_le
        (insertMaxPerm_self u σ ▸ le_max_left _ _)
    · exact (insertMaxPerm_lt_last_of_ne σ htp).trans_le
        (insertMaxPerm_self v σ ▸ le_max_right _ _)
  rw [boxCoord_pair (insertMaxPerm p σ) huv]
  dsimp only
  simp only [htlt.le, ↓reduceIte]
  split_ifs <;> omega

private lemma polyH_one (S : Finset (ℕ × ℕ)) : polyH 1 S = 1 := by
  rw [polyH_def, jointDistPoly_def]
  have hsz12 : 1 < (pat12 S).pattern.size := by rw [pattern_pat12]; decide
  have hsz21 : 1 < (pat21 S).pattern.size := by rw [pattern_pat21]; decide
  have hcongr : ∑ ω : Equiv.Perm (Fin 1),
      (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount (pat12 S) *
        MvPolynomial.X (1 : Fin 2) ^ ω.meshCount (pat21 S) : MvPolynomial (Fin 2) ℕ) =
      ∑ _ω : Equiv.Perm (Fin 1), (1 : MvPolynomial (Fin 2) ℕ) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ω.meshCount_eq_zero_of_lt (pat12 S) hsz12, ω.meshCount_eq_zero_of_lt (pat21 S) hsz21,
      pow_zero, pow_zero, mul_one]
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_one, one_smul]

private lemma coeff_X_zero_mul_single (P : MvPolynomial (Fin 2) ℕ) (k ℓ : ℕ) :
    (MvPolynomial.X 0 * P).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
      if k = 0 then 0 else P.coeff (Finsupp.single 0 (k - 1) + Finsupp.single 1 ℓ) := by
  cases k with
  | zero =>
    rw [MvPolynomial.coeff_X_mul']
    simp
  | succ k =>
    have heq : Finsupp.single (0 : Fin 2) (k + 1) + Finsupp.single 1 ℓ =
        Finsupp.single 0 1 + (Finsupp.single 0 k + Finsupp.single 1 ℓ) := by
      rw [add_comm k 1, Finsupp.single_add, add_assoc]
    rw [heq, MvPolynomial.coeff_X_mul]
    simp

private lemma coeff_X_one_mul_single (P : MvPolynomial (Fin 2) ℕ) (k ℓ : ℕ) :
    (MvPolynomial.X 1 * P).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
      if ℓ = 0 then 0 else P.coeff (Finsupp.single 0 k + Finsupp.single 1 (ℓ - 1)) := by
  cases ℓ with
  | zero =>
    rw [MvPolynomial.coeff_X_mul']
    simp
  | succ ℓ =>
    have heq : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (ℓ + 1) =
        Finsupp.single 1 1 + (Finsupp.single 0 k + Finsupp.single 1 ℓ) := by
      rw [add_comm ℓ 1, Finsupp.single_add, ← add_assoc,
        add_comm (Finsupp.single (0 : Fin 2) k) (Finsupp.single 1 1), add_assoc]
    rw [heq, MvPolynomial.coeff_X_mul]
    simp

/-- Solves the recurrence `polyH (m + 2) S = (C m + X 0 + X 1) * polyH (m + 1) S` in closed
Stirling form (lines 541–555 of `mesh_pattern_123_132-antipodal-r2.tex`). -/
private lemma cardH_succ_of_polyH_rec {S : Finset (ℕ × ℕ)}
    (hrec : ∀ m : ℕ, polyH (m + 2) S =
      (MvPolynomial.C m + MvPolynomial.X 0 + MvPolynomial.X 1) * polyH (m + 1) S)
    (m k ℓ : ℕ) :
    cardH (m + 1) S k ℓ = (k + ℓ).choose k * m.stirlingFirst (k + ℓ) := by
  induction m generalizing k ℓ with
  | zero =>
    have h1 := congrArg (fun P : MvPolynomial (Fin 2) ℕ ↦
      P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ)) (polyH_one S)
    rw [polyH_def, coeff_jointDistPoly, ← cardH_def] at h1
    have hone : (1 : MvPolynomial (Fin 2) ℕ).coeff
        (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
        if k = 0 ∧ ℓ = 0 then 1 else 0 := by
      rw [MvPolynomial.coeff_one]
      have hiff : 0 = Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ ↔ k = 0 ∧ ℓ = 0 := by
        constructor
        · intro h
          have h0 := DFunLike.congr_fun h 0
          have h1' := DFunLike.congr_fun h 1
          simp at h0 h1'
          exact ⟨h0.symm, h1'.symm⟩
        · rintro ⟨rfl, rfl⟩; simp
      simp [hiff]
    rw [h1, hone]
    cases k with
    | zero =>
      cases ℓ <;> simp
    | succ k =>
      rw [show k + 1 + ℓ = (k + ℓ) + 1 by omega, Nat.stirlingFirst_zero_succ, mul_zero]
      simp
  | succ m ih =>
    have hadd_coeff : ∀ P Q : MvPolynomial (Fin 2) ℕ,
        (P + Q).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
          P.coeff (Finsupp.single 0 k + Finsupp.single 1 ℓ) +
            Q.coeff (Finsupp.single 0 k + Finsupp.single 1 ℓ) := fun _ _ ↦ rfl
    have hc := congrArg (fun P : MvPolynomial (Fin 2) ℕ ↦
      P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ)) (hrec m)
    simp only [add_mul, hadd_coeff, MvPolynomial.coeff_C_mul,
      coeff_X_zero_mul_single, coeff_X_one_mul_single] at hc
    simp only [polyH_def, coeff_jointDistPoly, ← cardH_def] at hc
    rw [hc, ih k ℓ]
    cases k with
    | zero =>
      cases ℓ with
      | zero =>
        cases m <;> simp [Nat.stirlingFirst_succ_zero]
      | succ ℓ =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          zero_add, ih 0 ℓ, Nat.choose_zero_right, one_mul, Nat.stirlingFirst_succ_succ]
        ring
    | succ k =>
      cases ℓ with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          add_zero, ih k 0, Nat.choose_self, one_mul, Nat.stirlingFirst_succ_succ]
      | succ ℓ =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          ih k (ℓ + 1), ih (k + 1) ℓ]
        have hkl : k + 1 + ℓ = k + (ℓ + 1) := by omega
        have hkl' : k + 1 + (ℓ + 1) = (k + (ℓ + 1)) + 1 := by omega
        have hch : (k + 1 + (ℓ + 1)).choose (k + 1) =
            (k + (ℓ + 1)).choose k + (k + 1 + ℓ).choose (k + 1) := by
          rw [hkl', ← hkl, Nat.choose_succ_succ]
        rw [hkl', Nat.stirlingFirst_succ_succ, ← hkl', hch, hkl]
        ring

private lemma isJointlyEquidistributed12And21_of_polyH_rec {S : Finset (ℕ × ℕ)}
    (hrec : ∀ m : ℕ, polyH (m + 2) S =
      (MvPolynomial.C m + MvPolynomial.X 0 + MvPolynomial.X 1) * polyH (m + 1) S) :
    IsJointlyEquidistributed12And21 S := by
  rw [isJointlyEquidistributed12And21_iff, isJointEquidistributed_def]
  intro n k ℓ
  cases n with
  | zero => simp [jointMeshCount_zero, and_comm]
  | succ m =>
    rw [← cardH_def, ← cardH_def, cardH_succ_of_polyH_rec hrec, cardH_succ_of_polyH_rec hrec,
      add_comm ℓ k, Nat.choose_symm_add]

/-! ### Theorems 2.2 (`thm-KL-1`) and 2.3 (`thm-box-all`) -/

/-- Kitaev–Liese `2 × 2` corner box shading `{(0, 0), (0, 1), (1, 0), (1, 1)}` (Theorem 2.2). -/
@[expose] def klBoxShading : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (1, 1)}

theorem klBoxShading_def : klBoxShading = {(0, 0), (0, 1), (1, 0), (1, 1)} := rfl

private lemma eq_zero_one_of_occ_klBoxShading_insertMaxPerm {m : ℕ} {p u v : Fin (m + 2)}
    (σ : Equiv.Perm (Fin (m + 1))) (huv : u < v) (hp : u = p ∨ v = p)
    (hno : ∀ t : Fin (m + 2), t ≠ u → t ≠ v →
      boxCoord {u, v} (insertMaxPerm p σ) t ∉ klBoxShading) :
    u = 0 ∧ v = ⟨1, by omega⟩ := by
  have hu0 : u = 0 := by
    by_contra hu
    have h0u : (0 : Fin (m + 2)) < u := Fin.pos_of_ne_zero hu
    have htu : (0 : Fin (m + 2)) ≠ u := ne_of_lt h0u
    have htv : (0 : Fin (m + 2)) ≠ v := ne_of_lt (h0u.trans huv)
    have hy := boxCoord_snd_lt_two_of_mem_insertMaxPerm σ huv hp htu htv
    have hx : (boxCoord {u, v} (insertMaxPerm p σ) 0).1 = 0 := by
      rw [boxCoord_pair (insertMaxPerm p σ) huv]; simp [h0u.le]
    apply hno 0 htu htv
    rcases hbox : boxCoord {u, v} (insertMaxPerm p σ) 0 with ⟨x, y⟩
    rw [hbox] at hx hy; dsimp at hx hy; subst hx
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> decide
  subst hu0
  refine ⟨rfl, ?_⟩
  by_contra hv1
  have hvgt : 1 < v.val := by
    have : 0 < v.val := huv
    have : v.val ≠ 1 := fun h ↦ hv1 (Fin.ext h)
    omega
  let t : Fin (m + 2) := ⟨1, by omega⟩
  have htval : t.val = 1 := rfl
  have htu : t ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [htval] at this
  have htv : t ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have hy := boxCoord_snd_lt_two_of_mem_insertMaxPerm σ huv hp htu htv
  have hx : (boxCoord {0, v} (insertMaxPerm p σ) t).1 = 1 := by
    rw [boxCoord_pair (insertMaxPerm p σ) huv]
    have h1 : ¬ (t ≤ 0) := fun h ↦ by rw [Fin.le_def] at h; simp [htval] at h
    have h2 : t ≤ v := Fin.le_def.mpr (by omega)
    simp [h1, h2]
  apply hno t htu htv
  rcases hbox : boxCoord {0, v} (insertMaxPerm p σ) t with ⟨x, y⟩
  rw [hbox] at hx hy; dsimp at hx hy; subst hx
  have : y = 0 ∨ y = 1 := by omega
  rcases this with rfl | rfl <;> decide

private lemma polyH_succ_succ_klBoxShading (m : ℕ) :
    polyH (m + 2) klBoxShading =
      (MvPolynomial.C m + MvPolynomial.X 0 + MvPolynomial.X 1) * polyH (m + 1) klBoxShading := by
  let p₁ : Fin (m + 2) := ⟨1, by omega⟩
  have hp1_val : p₁.val = 1 := rfl
  have hp1_ne_0 : p₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [hp1_val] at this
  have h0_lt_p1 : (0 : Fin (m + 2)) < p₁ := Fin.lt_def.mpr (by simp [hp1_val])
  have hrow2 : (0, 2) ∉ klBoxShading ∧ (1, 2) ∉ klBoxShading ∧ (2, 2) ∉ klBoxShading := by decide
  refine polyH_succ_succ_of_insertMax (p₁ := p₁) (p₂ := 0) hp1_ne_0
    (fun p σ ↦ meshOccCount_pat12_insertMaxPerm_eq hrow2 p p₁ 0 σ fun u v huvp ↦ ?_)
    (fun p σ ↦ meshOccCount_pat21_insertMaxPerm_eq hrow2 p 0 p₁ σ fun u v huvp ↦ ?_)
  · constructor
    · intro hocc
      rcases (isOcc12_def _ _ _ _).mp hocc with ⟨huv, hπuv, hno⟩
      obtain ⟨rfl, hv⟩ := eq_zero_one_of_occ_klBoxShading_insertMaxPerm σ huv huvp hno
      rcases huvp with rfl | rfl
      · exact absurd hπuv (not_lt_of_ge (insertMaxPerm_self 0 σ ▸ Fin.le_last _))
      · exact ⟨hv, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [isOcc12_def]
      refine ⟨h0_lt_p1, ?_, fun t ht0 ht1 ↦ ?_⟩
      · rw [insertMaxPerm_self]
        exact insertMaxPerm_lt_last_of_ne σ hp1_ne_0.symm
      · have hgt : p₁ < t := Fin.lt_def.mpr (by
          have h0 : t.val ≠ 0 := fun h ↦ ht0 (Fin.ext h)
          have h1 : t.val ≠ 1 := fun h ↦ ht1 (Fin.ext (h.trans hp1_val.symm))
          omega)
        rw [boxCoord_pair (insertMaxPerm p₁ σ) h0_lt_p1]
        simp only [not_le_of_gt (h0_lt_p1.trans hgt), not_le_of_gt hgt, ↓reduceIte]
        split_ifs <;> decide
  · constructor
    · intro hocc
      rcases (isOcc21_def _ _ _ _).mp hocc with ⟨huv, hπvu, hno⟩
      obtain ⟨hu, hv⟩ := eq_zero_one_of_occ_klBoxShading_insertMaxPerm σ huv huvp hno
      rcases huvp with rfl | rfl
      · exact ⟨hu, rfl, hv⟩
      · exact absurd hπvu (not_lt_of_ge (insertMaxPerm_self v σ ▸ Fin.le_last _))
    · rintro ⟨rfl, rfl, rfl⟩
      rw [isOcc21_def]
      refine ⟨h0_lt_p1, ?_, fun t ht0 ht1 ↦ ?_⟩
      · rw [insertMaxPerm_self]
        exact insertMaxPerm_lt_last_of_ne σ hp1_ne_0
      · have hgt : p₁ < t := Fin.lt_def.mpr (by
          have h0 : t.val ≠ 0 := fun h ↦ ht0 (Fin.ext h)
          have h1 : t.val ≠ 1 := fun h ↦ ht1 (Fin.ext (h.trans hp1_val.symm))
          omega)
        rw [boxCoord_pair (insertMaxPerm 0 σ) h0_lt_p1]
        simp only [not_le_of_gt (h0_lt_p1.trans hgt), not_le_of_gt hgt, ↓reduceIte]
        split_ifs <;> decide

/-- **Theorem 2.2 (`thm-KL-1`, Kitaev–Liese)**: `(12, {(0, 0), (0, 1), (1, 0), (1, 1)})` and
`(21, {(0, 0), (0, 1), (1, 0), (1, 1)})` are jointly equidistributed. -/
theorem thm_KL_one : IsJointlyEquidistributed12And21 {(0, 0), (0, 1), (1, 0), (1, 1)} :=
  isJointlyEquidistributed12And21_of_polyH_rec polyH_succ_succ_klBoxShading

theorem isJointlyEquidistributed12And21_klBoxShading :
    IsJointlyEquidistributed12And21 klBoxShading :=
  thm_KL_one

/-- Reversal of Kitaev–Liese's pattern yields `innerX1 17` (`mesh_pattern_123_132-antipodal-r2.tex`
line 493). -/
theorem isJointlyEquidistributed12And21_innerX1_seventeen :
    IsJointlyEquidistributed12And21 (innerX1 17) := by
  have hkl : ∀ b ∈ klBoxShading, b.1 ≤ 2 ∧ b.2 ≤ 2 := by decide
  have hflip : vertFlip2 klBoxShading = innerX1 17 := by decide
  have h0 : IsJointEquidistributed (pat12 klBoxShading) (pat21 klBoxShading) :=
    (isJointlyEquidistributed12And21_iff _).mp isJointlyEquidistributed12And21_klBoxShading
  have hrev := (isJointEquidistributed_reverse_iff (pat12 klBoxShading) (pat21 klBoxShading)).mpr
    h0
  rw [reverse_pat12 hkl, reverse_pat21 hkl, hflip] at hrev
  exact (isJointlyEquidistributed12And21_iff _).mpr hrev.symm

/-- Complementation of Kitaev–Liese's pattern yields `innerX1 18`
(`mesh_pattern_123_132-antipodal-r2.tex` line 493). -/
theorem isJointlyEquidistributed12And21_innerX1_eighteen :
    IsJointlyEquidistributed12And21 (innerX1 18) := by
  have hkl : ∀ b ∈ klBoxShading, b.1 ≤ 2 ∧ b.2 ≤ 2 := by decide
  have hflip : horizFlip2 klBoxShading = innerX1 18 := by decide
  have h0 : IsJointEquidistributed (pat12 klBoxShading) (pat21 klBoxShading) :=
    (isJointlyEquidistributed12And21_iff _).mp isJointlyEquidistributed12And21_klBoxShading
  have hcomp :=
    (isJointEquidistributed_complement_iff (pat12 klBoxShading) (pat21 klBoxShading)).mpr h0
  rw [complement_pat12 hkl, complement_pat21 hkl, hflip] at hcomp
  exact (isJointlyEquidistributed12And21_iff _).mpr hcomp.symm

/-- **Theorem 2.3 (`thm-box-all`)**, `X^(1)_17` joint equidistribution. -/
theorem isJointlyEquidistributed_shadingX1_seventeen :
    IsJointlyEquidistributed123And132 (shadingX1 17) :=
  (reduction_lemma (innerX1 17)).mpr isJointlyEquidistributed12And21_innerX1_seventeen

/-- **Theorem 2.3 (`thm-box-all`)**, `X^(1)_18` joint equidistribution. -/
theorem isJointlyEquidistributed_shadingX1_eighteen :
    IsJointlyEquidistributed123And132 (shadingX1 18) :=
  (reduction_lemma (innerX1 18)).mpr isJointlyEquidistributed12And21_innerX1_eighteen

/-- **Theorem 2.3 (`thm-box-all`)**, `Y^(1)_17` joint equidistribution. -/
theorem isJointlyEquidistributed_shadingY1_seventeen :
    IsJointlyEquidistributed123And132 (shadingY1 17) := by
  rw [← transposeShading_shadingX1, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX1_seventeen

/-- **Theorem 2.3 (`thm-box-all`)**, `Y^(1)_18` joint equidistribution. -/
theorem isJointlyEquidistributed_shadingY1_eighteen :
    IsJointlyEquidistributed123And132 (shadingY1 18) := by
  rw [← transposeShading_shadingX1, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX1_eighteen

/-- **Theorem 2.3 (`thm-box-all`)**, shared joint distribution across all four pairs
`X^(1)_17`, `X^(1)_18`, `Y^(1)_17`, and `Y^(1)_18`. -/
theorem sameJointDistribution_shadingX1_seventeen_eighteen_Y1 {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 17, shadingX1 18, shadingY1 17, shadingY1 18} :
      Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 17) := by
  have h18_17 : SameJointDistribution12And21 (innerX1 18) (innerX1 17) := by
    have hrc : vertFlip2 (horizFlip2 (innerX1 17)) = innerX1 18 := by decide
    rw [← hrc]
    exact sameJointDistribution12And21_symm
      (sameJointDistribution12And21_revComplement (innerX1_le_two 17))
  have hX18 : SameJointDistribution123And132 (shadingX1 18) (shadingX1 17) :=
    sameJointDistribution_liftShading_baseX1 h18_17
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact sameJointDistribution123And132_refl _
  · exact hX18
  · exact sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 17)
  · exact sameJointDistribution123And132_trans
      (sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 18)) hX18

/-! ### Lemma 2.5 (`lem-pairs-17-36`): Stirling distributions on `innerX1 9`, `13`, and `17` -/

private lemma eq_zero_last_of_occ_innerX1_nine_insertMaxPerm {m : ℕ} {p u v : Fin (m + 2)}
    (σ : Equiv.Perm (Fin (m + 1))) (huv : u < v) (hp : u = p ∨ v = p)
    (hno : ∀ t : Fin (m + 2), t ≠ u → t ≠ v →
      boxCoord {u, v} (insertMaxPerm p σ) t ∉ innerX1 9) :
    u = 0 ∧ v = Fin.last (m + 1) := by
  have hu0 : u = 0 := by
    by_contra hu
    have h0u : (0 : Fin (m + 2)) < u := Fin.pos_of_ne_zero hu
    have htu : (0 : Fin (m + 2)) ≠ u := ne_of_lt h0u
    have htv : (0 : Fin (m + 2)) ≠ v := ne_of_lt (h0u.trans huv)
    have hy := boxCoord_snd_lt_two_of_mem_insertMaxPerm σ huv hp htu htv
    have hx : (boxCoord {u, v} (insertMaxPerm p σ) 0).1 = 0 := by
      rw [boxCoord_pair (insertMaxPerm p σ) huv]; simp [h0u.le]
    apply hno 0 htu htv
    rcases hbox : boxCoord {u, v} (insertMaxPerm p σ) 0 with ⟨x, y⟩
    rw [hbox] at hx hy; dsimp at hx hy; subst hx
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> decide
  refine ⟨hu0, ?_⟩
  by_contra hvl
  have hvlt : v < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last v) hvl
  have htu : Fin.last (m + 1) ≠ u := ne_of_gt (huv.trans hvlt)
  have htv : Fin.last (m + 1) ≠ v := ne_of_gt hvlt
  have hy := boxCoord_snd_lt_two_of_mem_insertMaxPerm σ huv hp htu htv
  have hx : (boxCoord {u, v} (insertMaxPerm p σ) (Fin.last (m + 1))).1 = 2 := by
    rw [boxCoord_pair (insertMaxPerm p σ) huv]
    simp [not_le_of_gt (huv.trans hvlt), not_le_of_gt hvlt]
  apply hno (Fin.last (m + 1)) htu htv
  rcases hbox : boxCoord {u, v} (insertMaxPerm p σ) (Fin.last (m + 1)) with ⟨x, y⟩
  rw [hbox] at hx hy; dsimp at hx hy; subst hx
  have : y = 0 ∨ y = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- **Lemma 2.5(i) recurrence** (`genera-pair len 2 12 15`, line 537):
`H_{m+2}(x, y) = (m + x + y) H_{m+1}(x, y)` for `innerX1 9 = {(0, 0), (0, 1), (2, 0), (2, 1)}`. -/
theorem polyH_succ_succ_innerX1_nine (m : ℕ) :
    polyH (m + 2) (innerX1 9) =
      (MvPolynomial.C m + MvPolynomial.X 0 + MvPolynomial.X 1) * polyH (m + 1) (innerX1 9) := by
  let L : Fin (m + 2) := Fin.last (m + 1)
  have hL_ne_0 : L ≠ 0 := Fin.last_pos.ne'
  have h0_lt_L : (0 : Fin (m + 2)) < L := Fin.last_pos
  have hrow2 : (0, 2) ∉ innerX1 9 ∧ (1, 2) ∉ innerX1 9 ∧ (2, 2) ∉ innerX1 9 := by decide
  refine polyH_succ_succ_of_insertMax (p₁ := L) (p₂ := 0) hL_ne_0
    (fun p σ ↦ meshOccCount_pat12_insertMaxPerm_eq hrow2 p L 0 σ fun u v huvp ↦ ?_)
    (fun p σ ↦ meshOccCount_pat21_insertMaxPerm_eq hrow2 p 0 L σ fun u v huvp ↦ ?_)
  · constructor
    · intro hocc
      rcases (isOcc12_def _ _ _ _).mp hocc with ⟨huv, hπuv, hno⟩
      obtain ⟨rfl, hv⟩ := eq_zero_last_of_occ_innerX1_nine_insertMaxPerm σ huv huvp hno
      rcases huvp with rfl | rfl
      · exact absurd hπuv (not_lt_of_ge (insertMaxPerm_self 0 σ ▸ Fin.le_last _))
      · exact ⟨hv, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [isOcc12_def]
      refine ⟨h0_lt_L, ?_, fun t ht0 _ ↦ ?_⟩
      · rw [insertMaxPerm_self]; exact insertMaxPerm_lt_last_of_ne σ hL_ne_0.symm
      · have htL_le : t ≤ L := Fin.le_last t
        rw [boxCoord_pair (insertMaxPerm L σ) h0_lt_L]
        simp only [not_le_of_gt (Fin.pos_of_ne_zero ht0), htL_le, ↓reduceIte]
        split_ifs <;> decide
  · constructor
    · intro hocc
      rcases (isOcc21_def _ _ _ _).mp hocc with ⟨huv, hπvu, hno⟩
      obtain ⟨hu, hv⟩ := eq_zero_last_of_occ_innerX1_nine_insertMaxPerm σ huv huvp hno
      rcases huvp with rfl | rfl
      · exact ⟨hu, rfl, hv⟩
      · exact absurd hπvu (not_lt_of_ge (insertMaxPerm_self v σ ▸ Fin.le_last _))
    · rintro ⟨rfl, rfl, rfl⟩
      rw [isOcc21_def]
      refine ⟨h0_lt_L, ?_, fun t ht0 _ ↦ ?_⟩
      · rw [insertMaxPerm_self]; exact insertMaxPerm_lt_last_of_ne σ hL_ne_0
      · have htL_le : t ≤ L := Fin.le_last t
        rw [boxCoord_pair (insertMaxPerm 0 σ) h0_lt_L]
        simp only [not_le_of_gt (Fin.pos_of_ne_zero ht0), htL_le, ↓reduceIte]
        split_ifs <;> decide

private lemma eq_penult_last_of_occ_innerX1_seventeen_insertMaxPerm {m : ℕ} {p u v : Fin (m + 2)}
    (σ : Equiv.Perm (Fin (m + 1))) (huv : u < v) (hp : u = p ∨ v = p)
    (hno : ∀ t : Fin (m + 2), t ≠ u → t ≠ v →
      boxCoord {u, v} (insertMaxPerm p σ) t ∉ innerX1 17) :
    u = ⟨m, by omega⟩ ∧ v = Fin.last (m + 1) := by
  have hvL : v = Fin.last (m + 1) := by
    by_contra hvl
    have hvlt : v < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last v) hvl
    have htu : Fin.last (m + 1) ≠ u := ne_of_gt (huv.trans hvlt)
    have htv : Fin.last (m + 1) ≠ v := ne_of_gt hvlt
    have hy := boxCoord_snd_lt_two_of_mem_insertMaxPerm σ huv hp htu htv
    have hx : (boxCoord {u, v} (insertMaxPerm p σ) (Fin.last (m + 1))).1 = 2 := by
      rw [boxCoord_pair (insertMaxPerm p σ) huv]
      simp [not_le_of_gt (huv.trans hvlt), not_le_of_gt hvlt]
    apply hno (Fin.last (m + 1)) htu htv
    rcases hbox : boxCoord {u, v} (insertMaxPerm p σ) (Fin.last (m + 1)) with ⟨x, y⟩
    rw [hbox] at hx hy; dsimp at hx hy; subst hx
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> decide
  subst hvL
  refine ⟨?_, rfl⟩
  by_contra hum
  have hult : u.val < m := by
    have : u.val < m + 1 := huv
    have : u.val ≠ m := fun h ↦ hum (Fin.ext h)
    omega
  let t : Fin (m + 2) := ⟨m, by omega⟩
  have htval : t.val = m := rfl
  have htu : t ≠ u := fun h ↦ by have := congrArg Fin.val h; omega
  have htv : t ≠ Fin.last (m + 1) := fun h ↦ by
    have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
  have hy := boxCoord_snd_lt_two_of_mem_insertMaxPerm σ huv hp htu htv
  have hx : (boxCoord {u, Fin.last (m + 1)} (insertMaxPerm p σ) t).1 = 1 := by
    rw [boxCoord_pair (insertMaxPerm p σ) huv]
    have h1 : ¬ (t ≤ u) := not_le_of_gt (Fin.lt_def.mpr hult)
    simp [h1, Fin.le_last t]
  apply hno t htu htv
  rcases hbox : boxCoord {u, Fin.last (m + 1)} (insertMaxPerm p σ) t with ⟨x, y⟩
  rw [hbox] at hx hy; dsimp at hx hy; subst hx
  have : y = 0 ∨ y = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- **Lemma 2.5(iii) recurrence** (line 570):
`H_{m+2}(x, y) = (m + x + y) H_{m+1}(x, y)` for `innerX1 17 = {(1, 0), (1, 1), (2, 0), (2, 1)}`. -/
theorem polyH_succ_succ_innerX1_seventeen (m : ℕ) :
    polyH (m + 2) (innerX1 17) =
      (MvPolynomial.C m + MvPolynomial.X 0 + MvPolynomial.X 1) * polyH (m + 1) (innerX1 17) := by
  let U : Fin (m + 2) := ⟨m, by omega⟩
  let L : Fin (m + 2) := Fin.last (m + 1)
  have hUval : U.val = m := rfl
  have hLval : L.val = m + 1 := rfl
  have hLU : L ≠ U := fun h ↦ by have := congrArg Fin.val h; omega
  have hU_lt_L : U < L := Fin.lt_def.mpr (by omega)
  have hrow2 : (0, 2) ∉ innerX1 17 ∧ (1, 2) ∉ innerX1 17 ∧ (2, 2) ∉ innerX1 17 := by decide
  refine polyH_succ_succ_of_insertMax (p₁ := L) (p₂ := U) hLU
    (fun p σ ↦ meshOccCount_pat12_insertMaxPerm_eq hrow2 p L U σ fun u v huvp ↦ ?_)
    (fun p σ ↦ meshOccCount_pat21_insertMaxPerm_eq hrow2 p U L σ fun u v huvp ↦ ?_)
  · constructor
    · intro hocc
      rcases (isOcc12_def _ _ _ _).mp hocc with ⟨huv, hπuv, hno⟩
      obtain ⟨hu, hv⟩ := eq_penult_last_of_occ_innerX1_seventeen_insertMaxPerm σ huv huvp hno
      rcases huvp with rfl | rfl
      · rw [hu] at hπuv
        exact absurd hπuv (not_lt_of_ge (insertMaxPerm_self U σ ▸ Fin.le_last _))
      · exact ⟨hv, hu, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [isOcc12_def]
      refine ⟨hU_lt_L, ?_, fun t htU htL ↦ ?_⟩
      · rw [insertMaxPerm_self]; exact insertMaxPerm_lt_last_of_ne σ hLU.symm
      · have ht_le : t ≤ U := Fin.le_def.mpr (by
          have _h1 : t.val ≠ m := fun h ↦ htU (Fin.ext (h.trans hUval.symm))
          have h2 : t.val ≠ m + 1 := fun h ↦ htL (Fin.ext (h.trans hLval.symm))
          have h3 := t.isLt
          omega)
        rw [boxCoord_pair (insertMaxPerm L σ) hU_lt_L]
        simp only [ht_le, ↓reduceIte]
        split_ifs <;> decide
  · constructor
    · intro hocc
      rcases (isOcc21_def _ _ _ _).mp hocc with ⟨huv, hπvu, hno⟩
      obtain ⟨hu, hv⟩ := eq_penult_last_of_occ_innerX1_seventeen_insertMaxPerm σ huv huvp hno
      rcases huvp with rfl | rfl
      · exact ⟨hu, rfl, hv⟩
      · exact absurd hπvu (not_lt_of_ge (insertMaxPerm_self v σ ▸ Fin.le_last _))
    · rintro ⟨rfl, rfl, rfl⟩
      rw [isOcc21_def]
      refine ⟨hU_lt_L, ?_, fun t htU htL ↦ ?_⟩
      · rw [insertMaxPerm_self]; exact insertMaxPerm_lt_last_of_ne σ hLU
      · have ht_le : t ≤ U := Fin.le_def.mpr (by
          have _h1 : t.val ≠ m := fun h ↦ htU (Fin.ext (h.trans hUval.symm))
          have h2 : t.val ≠ m + 1 := fun h ↦ htL (Fin.ext (h.trans hLval.symm))
          have h3 := t.isLt
          omega)
        rw [boxCoord_pair (insertMaxPerm U σ) hU_lt_L]
        simp only [ht_le, ↓reduceIte]
        split_ifs <;> decide

theorem cardH_succ_innerX1_nine (m k ℓ : ℕ) :
    cardH (m + 1) (innerX1 9) k ℓ = (k + ℓ).choose k * m.stirlingFirst (k + ℓ) :=
  cardH_succ_of_polyH_rec polyH_succ_succ_innerX1_nine m k ℓ

theorem cardH_succ_innerX1_seventeen (m k ℓ : ℕ) :
    cardH (m + 1) (innerX1 17) k ℓ = (k + ℓ).choose k * m.stirlingFirst (k + ℓ) :=
  cardH_succ_of_polyH_rec polyH_succ_succ_innerX1_seventeen m k ℓ

private lemma eq_zero_of_occ_innerX1_thirteen {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    {u v : Fin (m + 1)} (huv : u < v)
    (hno : ∀ t : Fin (m + 1), t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ innerX1 13) :
    u = 0 := by
  by_contra hu0
  have h0u : (0 : Fin (m + 1)) < u := Fin.pos_of_ne_zero hu0
  have hx : (boxCoord {u, v} π 0).1 = 0 := by
    rw [boxCoord_pair π huv]; simp [h0u.le]
  have hy : (boxCoord {u, v} π 0).2 ≤ 2 :=
    (boxCoord_snd_le_card _ _ _).trans ((Finset.card_insert_le _ _).trans (by simp))
  apply hno 0 (ne_of_lt h0u) (ne_of_lt (h0u.trans huv))
  rcases hbox : boxCoord {u, v} π 0 with ⟨x, y⟩
  rw [hbox] at hx hy; dsimp at hx hy; subst hx
  have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private lemma isOcc12_innerX1_thirteen_buildFirstSplit_iff {m r : ℕ} (hr : r ≤ m)
    (D : UpperPosSubsets m r) (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r)))
    (b : Fin r) :
    IsOcc12 (innerX1 13) (buildFirstSplit hr D σD σC) 0 (upperPosEmb D b) ↔
      σD.IsRightToLeftMinAt b := by
  have h0b : 0 < upperPosEmb D b := upperPosEmb_pos D b
  have hπ0b : buildFirstSplit hr D σD σC 0 < buildFirstSplit hr D σD σC (upperPosEmb D b) := by
    rw [Fin.lt_def, buildFirstSplit_zero, buildFirstSplit_upperPosEmb]; dsimp; omega
  rw [isOcc12_def, Equiv.Perm.isRightToLeftMinAt_def]
  simp only [h0b, hπ0b, true_and]
  constructor
  · intro hno b' hbb'
    by_contra hnot
    have hne : σD b ≠ σD b' := fun h ↦ ne_of_lt hbb' (σD.injective h)
    have hlt : σD b' < σD b := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
    have hbt : upperPosEmb D b < upperPosEmb D b' := (upperPosEmb_lt_iff D b b').mpr hbb'
    apply hno (upperPosEmb D b') (ne_of_gt (upperPosEmb_pos D b')) (ne_of_gt hbt)
    rw [boxCoord_pair (buildFirstSplit hr D σD σC) h0b]
    have h1 : ¬ (upperPosEmb D b' ≤ 0) := not_le_of_gt (upperPosEmb_pos D b')
    have h2 : ¬ (upperPosEmb D b' ≤ upperPosEmb D b) := not_le_of_gt hbt
    have h3 : ¬ (buildFirstSplit hr D σD σC (upperPosEmb D b') ≤
        min (buildFirstSplit hr D σD σC 0) (buildFirstSplit hr D σD σC (upperPosEmb D b))) := by
      rw [min_eq_left hπ0b.le, Fin.le_def, buildFirstSplit_upperPosEmb, buildFirstSplit_zero]
      dsimp; omega
    have h4 : buildFirstSplit hr D σD σC (upperPosEmb D b') ≤
        max (buildFirstSplit hr D σD σC 0) (buildFirstSplit hr D σD σC (upperPosEmb D b)) := by
      rw [max_eq_right hπ0b.le, Fin.le_def, buildFirstSplit_upperPosEmb,
        buildFirstSplit_upperPosEmb]
      dsimp; omega
    simp only [h1, h2, h3, h4, ↓reduceIte]; decide
  · intro hrtl t ht0 htb
    have h0t : 0 < t := Fin.pos_of_ne_zero ht0
    rcases eq_zero_or_upper_or_lower D t with rfl | ⟨b', rfl⟩ | ⟨a, rfl⟩
    · exact absurd rfl ht0
    · have _hbb' : b' ≠ b := fun h ↦ htb (h ▸ rfl)
      rw [boxCoord_pair (buildFirstSplit hr D σD σC) h0b, min_eq_left hπ0b.le,
        max_eq_right hπ0b.le]
      simp only [not_le_of_gt h0t, ↓reduceIte]
      by_cases hle : upperPosEmb D b' ≤ upperPosEmb D b
      · simp only [hle, ↓reduceIte]; split_ifs <;> decide
      · have hlt' : b < b' := (upperPosEmb_lt_iff D b b').mp (not_le.mp hle)
        have hval := hrtl b' hlt'
        have hnmax : ¬ (buildFirstSplit hr D σD σC (upperPosEmb D b') ≤
            buildFirstSplit hr D σD σC (upperPosEmb D b)) := by
          rw [Fin.le_def, buildFirstSplit_upperPosEmb, buildFirstSplit_upperPosEmb]
          dsimp; omega
        have hnmin : ¬ (buildFirstSplit hr D σD σC (upperPosEmb D b') ≤
            buildFirstSplit hr D σD σC 0) := by
          rw [Fin.le_def, buildFirstSplit_upperPosEmb, buildFirstSplit_zero]; dsimp; omega
        simp only [hle, hnmin, hnmax, ↓reduceIte]; decide
    · rw [boxCoord_pair (buildFirstSplit hr D σD σC) h0b, min_eq_left hπ0b.le]
      have hle0 : buildFirstSplit hr D σD σC (lowerPosEmb D a) ≤
          buildFirstSplit hr D σD σC 0 := by
        rw [Fin.le_def, buildFirstSplit_lowerPosEmb, buildFirstSplit_zero]
        exact le_of_lt (σC a).isLt
      simp only [not_le_of_gt h0t, hle0, ↓reduceIte]; split_ifs <;> decide

private lemma isOcc21_innerX1_thirteen_buildFirstSplit_iff {m r : ℕ} (hr : r ≤ m)
    (D : UpperPosSubsets m r) (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r)))
    (a : Fin (m - r)) :
    IsOcc21 (innerX1 13) (buildFirstSplit hr D σD σC) 0 (lowerPosEmb D a) ↔
      σC.IsRightToLeftMaxAt a := by
  have h0a : 0 < lowerPosEmb D a := lowerPosEmb_pos D a
  have hπa0 : buildFirstSplit hr D σD σC (lowerPosEmb D a) < buildFirstSplit hr D σD σC 0 := by
    rw [Fin.lt_def, buildFirstSplit_lowerPosEmb, buildFirstSplit_zero]
    exact (σC a).isLt
  rw [isOcc21_def, Equiv.Perm.isRightToLeftMaxAt_def]
  simp only [h0a, hπa0, true_and]
  constructor
  · intro hno a' haa'
    by_contra hnot
    have hne : σC a ≠ σC a' := fun h ↦ ne_of_lt haa' (σC.injective h)
    have hlt : σC a < σC a' := lt_of_le_of_ne (not_lt.mp hnot) hne
    have hat : lowerPosEmb D a < lowerPosEmb D a' := (lowerPosEmb_lt_iff D a a').mpr haa'
    apply hno (lowerPosEmb D a') (ne_of_gt (lowerPosEmb_pos D a')) (ne_of_gt hat)
    rw [boxCoord_pair (buildFirstSplit hr D σD σC) h0a]
    have h1 : ¬ (lowerPosEmb D a' ≤ 0) := not_le_of_gt (lowerPosEmb_pos D a')
    have h2 : ¬ (lowerPosEmb D a' ≤ lowerPosEmb D a) := not_le_of_gt hat
    have h3 : ¬ (buildFirstSplit hr D σD σC (lowerPosEmb D a') ≤
        min (buildFirstSplit hr D σD σC 0) (buildFirstSplit hr D σD σC (lowerPosEmb D a))) := by
      rw [min_eq_right hπa0.le, Fin.le_def, buildFirstSplit_lowerPosEmb,
        buildFirstSplit_lowerPosEmb]
      exact not_le_of_gt hlt
    have h4 : buildFirstSplit hr D σD σC (lowerPosEmb D a') ≤
        max (buildFirstSplit hr D σD σC 0) (buildFirstSplit hr D σD σC (lowerPosEmb D a)) := by
      rw [max_eq_left hπa0.le, Fin.le_def, buildFirstSplit_lowerPosEmb, buildFirstSplit_zero]
      exact le_of_lt (σC a').isLt
    simp only [h1, h2, h3, h4, ↓reduceIte]; decide
  · intro hrtl t ht0 hta
    have h0t : 0 < t := Fin.pos_of_ne_zero ht0
    rcases eq_zero_or_upper_or_lower D t with rfl | ⟨b, rfl⟩ | ⟨a', rfl⟩
    · exact absurd rfl ht0
    · rw [boxCoord_pair (buildFirstSplit hr D σD σC) h0a, min_eq_right hπa0.le,
        max_eq_left hπa0.le]
      have hnmax : ¬ (buildFirstSplit hr D σD σC (upperPosEmb D b) ≤
          buildFirstSplit hr D σD σC 0) := by
        rw [Fin.le_def, buildFirstSplit_upperPosEmb, buildFirstSplit_zero]; dsimp; omega
      have hnmin : ¬ (buildFirstSplit hr D σD σC (upperPosEmb D b) ≤
          buildFirstSplit hr D σD σC (lowerPosEmb D a)) :=
        fun h ↦ hnmax (h.trans hπa0.le)
      simp only [not_le_of_gt h0t, hnmin, hnmax, ↓reduceIte]; split_ifs <;> decide
    · have _haa' : a' ≠ a := fun h ↦ hta (h ▸ rfl)
      rw [boxCoord_pair (buildFirstSplit hr D σD σC) h0a, min_eq_right hπa0.le,
        max_eq_left hπa0.le]
      simp only [not_le_of_gt h0t, ↓reduceIte]
      by_cases hle : lowerPosEmb D a' ≤ lowerPosEmb D a
      · simp only [hle, ↓reduceIte]; split_ifs <;> decide
      · have hlt' : a < a' := (lowerPosEmb_lt_iff D a a').mp (not_le.mp hle)
        have hval := hrtl a' hlt'
        have hle_min : buildFirstSplit hr D σD σC (lowerPosEmb D a') ≤
            buildFirstSplit hr D σD σC (lowerPosEmb D a) := by
          rw [Fin.le_def, buildFirstSplit_lowerPosEmb, buildFirstSplit_lowerPosEmb]
          exact hval.le
        simp only [hle, hle_min, ↓reduceIte]; decide

private lemma meshOccCount_pat12_innerX1_thirteen_buildFirstSplit {m r : ℕ} (hr : r ≤ m)
    (D : UpperPosSubsets m r) (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) :
    (buildFirstSplit hr D σD σC).meshCount (pat12 (innerX1 13)) = σD.rmin := by
  rw [meshOccCount_pat12_eq_card, Equiv.Perm.rmin_def, Equiv.Perm.rminSet_def]
  symm
  refine Finset.card_bij (fun b _ ↦ (0, upperPosEmb D b))
    (fun b hb ↦ mem_occ12Finset.mpr
      ((isOcc12_innerX1_thirteen_buildFirstSplit_iff hr D σD σC b).mpr
        (Finset.mem_filter.mp hb).2))
    (fun _ _ _ _ h ↦ upperPosEmb_injective D (Prod.mk.inj h).2) fun ⟨u, v⟩ hq ↦ ?_
  rw [mem_occ12Finset] at hq
  rcases (isOcc12_def _ _ _ _).mp hq with ⟨huv, hπuv, hno⟩
  have hu0 := eq_zero_of_occ_innerX1_thirteen huv hno
  subst hu0
  rcases eq_zero_or_upper_or_lower D v with rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩
  · exact absurd huv (lt_irrefl _)
  · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isOcc12_innerX1_thirteen_buildFirstSplit_iff hr D σD σC b).mp hq⟩, rfl⟩
  · exfalso
    rw [Fin.lt_def, buildFirstSplit_zero, buildFirstSplit_lowerPosEmb] at hπuv
    exact not_lt_of_ge (le_of_lt (σC a).isLt) hπuv

private lemma meshOccCount_pat21_innerX1_thirteen_buildFirstSplit {m r : ℕ} (hr : r ≤ m)
    (D : UpperPosSubsets m r) (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) :
    (buildFirstSplit hr D σD σC).meshCount (pat21 (innerX1 13)) = σC.rmax := by
  rw [meshOccCount_pat21_eq_card, Equiv.Perm.rmax_def, Equiv.Perm.rmaxSet_def]
  symm
  refine Finset.card_bij (fun a _ ↦ (0, lowerPosEmb D a))
    (fun a ha ↦ mem_occ21Finset.mpr
      ((isOcc21_innerX1_thirteen_buildFirstSplit_iff hr D σD σC a).mpr
        (Finset.mem_filter.mp ha).2))
    (fun _ _ _ _ h ↦ lowerPosEmb_injective D (Prod.mk.inj h).2) fun ⟨u, v⟩ hq ↦ ?_
  rw [mem_occ21Finset] at hq
  rcases (isOcc21_def _ _ _ _).mp hq with ⟨huv, hπvu, hno⟩
  have hu0 := eq_zero_of_occ_innerX1_thirteen huv hno
  subst hu0
  rcases eq_zero_or_upper_or_lower D v with rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩
  · exact absurd huv (lt_irrefl _)
  · exfalso
    rw [Fin.lt_def, buildFirstSplit_upperPosEmb, buildFirstSplit_zero] at hπvu
    dsimp at hπvu; omega
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isOcc21_innerX1_thirteen_buildFirstSplit_iff hr D σD σC a).mp hq⟩, rfl⟩

/-- **Lemma 2.5(ii) convolution expansion** (line 565): `H_{m+1, k, ℓ}` for `innerX1 13` sums
right-to-left maxima (`c(i, ℓ)`) and right-to-left minima (`c(m - i, k)`) over `i = |C|`. -/
theorem cardH_succ_innerX1_thirteen_eq_sum (m k ℓ : ℕ) :
    cardH (m + 1) (innerX1 13) k ℓ =
      ∑ i ∈ Finset.range (m + 1), m.choose i * i.stirlingFirst ℓ * (m - i).stirlingFirst k := by
  rw [cardH_def, jointMeshCount_def]
  have hbij : #{ω : Equiv.Perm (Fin (m + 1)) |
      ω.meshCount (pat12 (innerX1 13)) = k ∧ ω.meshCount (pat21 (innerX1 13)) = ℓ} =
    #{x : Σ r : Fin (m + 1),
        UpperPosSubsets m r.val × Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (m - r.val)) |
      x.2.2.1.rmin = k ∧ x.2.2.2.rmax = ℓ} := by
    symm
    refine Finset.card_bij (fun x _ ↦ firstSplitSigmaEquiv m x)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ (firstSplitSigmaEquiv m).injective h) fun ω hω ↦ ?_
    · rcases Finset.mem_filter.mp hx with ⟨_, hk, hl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [firstSplitSigmaEquiv_apply, meshOccCount_pat12_innerX1_thirteen_buildFirstSplit]
        exact hk
      · rw [firstSplitSigmaEquiv_apply, meshOccCount_pat21_innerX1_thirteen_buildFirstSplit]
        exact hl
    · let x := (firstSplitSigmaEquiv m).symm ω
      have hxω : firstSplitSigmaEquiv m x = ω := (firstSplitSigmaEquiv m).apply_symm_apply ω
      rcases Finset.mem_filter.mp hω with ⟨_, hk, hl⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hxω⟩
      · rw [← meshOccCount_pat12_innerX1_thirteen_buildFirstSplit (Nat.lt_succ_iff.mp x.1.isLt)
          x.2.1 x.2.2.1 x.2.2.2, ← firstSplitSigmaEquiv_apply, hxω]
        exact hk
      · rw [← meshOccCount_pat21_innerX1_thirteen_buildFirstSplit (Nat.lt_succ_iff.mp x.1.isLt)
          x.2.1 x.2.2.1 x.2.2.2, ← firstSplitSigmaEquiv_apply, hxω]
        exact hl
  rw [hbij, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x ↦ x.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ r : Fin (m + 1),
      (∑ _x ∈ (Finset.univ.filter fun x : Σ r' : Fin (m + 1),
          UpperPosSubsets m r'.val × Equiv.Perm (Fin r'.val) × Equiv.Perm (Fin (m - r'.val)) ↦
          x.2.2.1.rmin = k ∧ x.2.2.2.rmax = ℓ).filter (fun x ↦ x.1 = r), 1) =
        m.choose r.val * r.val.stirlingFirst k * (m - r.val).stirlingFirst ℓ := fun r ↦ by
    rw [← Finset.card_eq_sum_ones]
    let P := (Finset.univ : Finset (UpperPosSubsets m r.val)) ×ˢ
      ((Finset.univ.filter fun σD : Equiv.Perm (Fin r.val) ↦ σD.rmin = k) ×ˢ
       (Finset.univ.filter fun σC : Equiv.Perm (Fin (m - r.val)) ↦ σC.rmax = ℓ))
    have hcardU : Fintype.card (UpperPosSubsets m r.val) = m.choose r.val := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcardP : #P = m.choose r.val * r.val.stirlingFirst k * (m - r.val).stirlingFirst ℓ := by
      dsimp only [P]
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, hcardU,
        card_filter_rmin_eq, card_filter_rmax_eq, mul_assoc]
    rw [← hcardP]
    symm
    refine Finset.card_bij (fun y _ ↦ ⟨r, y⟩)
      (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2) fun x hx ↦ ?_
    · rcases Finset.mem_product.mp hy with ⟨_, hy2⟩
      rcases Finset.mem_product.mp hy2 with ⟨hk, hl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2⟩, rfl⟩
    · rcases Finset.mem_filter.mp hx with ⟨hx1, rfl⟩
      rcases Finset.mem_filter.mp hx1 with ⟨_, hk, hl⟩
      exact ⟨x.2, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩⟩, rfl⟩
  simp_rw [hfib]
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ m.choose r * r.stirlingFirst k * (m - r).stirlingFirst ℓ) (m + 1),
    sum_choose_mul_stirlingFirst_symm, ← sum_choose_mul_stirlingFirst]

theorem cardH_succ_innerX1_thirteen (m k ℓ : ℕ) :
    cardH (m + 1) (innerX1 13) k ℓ = (k + ℓ).choose k * m.stirlingFirst (k + ℓ) := by
  rw [cardH_succ_innerX1_thirteen_eq_sum, sum_choose_mul_stirlingFirst]

/-- **Lemma 2.5 (`lem-pairs-17-36`), Eq. (3) (`recur-pairs-len 2 8-17`)**: closed-form Stirling
count `H_{n, k, ℓ} = (k + ℓ).choose k * c(n - 1, k + ℓ)` on `innerX1 9`, `13`, `17` (`n ≥ 1`). -/
theorem cardH_innerX1_lemma_2_5 {S : Finset (ℕ × ℕ)}
    (hS : S ∈ ({innerX1 9, innerX1 13, innerX1 17} : Finset (Finset (ℕ × ℕ))))
    {n : ℕ} (hn : 1 ≤ n) (k ℓ : ℕ) :
    cardH n S k ℓ = (k + ℓ).choose k * (n - 1).stirlingFirst (k + ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_singleton] at hS ⊢
  rcases hS with rfl | rfl | rfl
  · exact cardH_succ_innerX1_nine m k ℓ
  · exact cardH_succ_innerX1_thirteen m k ℓ
  · exact cardH_succ_innerX1_seventeen m k ℓ

/-- **Lemma 2.5 (`lem-pairs-17-36`), Eq. (4) (`genera-pairs-len 2 8-17`)**: bivariate generating
polynomial `H_n(x, y)` for `innerX1 9`, `13`, and `17` (`n ≥ 1`). -/
theorem polyH_innerX1_lemma_2_5 {S : Finset (ℕ × ℕ)}
    (hS : S ∈ ({innerX1 9, innerX1 13, innerX1 17} : Finset (Finset (ℕ × ℕ))))
    {n : ℕ} (hn : 1 ≤ n) :
    polyH n S =
      ∑ k ∈ Finset.range n, ∑ ℓ ∈ Finset.range n,
        MvPolynomial.C ((k + ℓ).choose k * (n - 1).stirlingFirst (k + ℓ)) *
          MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbound : ∀ ω : Equiv.Perm (Fin (m + 1)),
      ω.meshCount (pat12 S) ≤ m ∧ ω.meshCount (pat21 S) ≤ m := by
    intro ω
    let k := ω.meshCount (pat12 S)
    let ℓ := ω.meshCount (pat21 S)
    have hmem : ω ∈ setH (m + 1) S k ℓ := mem_setH.mpr ⟨rfl, rfl⟩
    have hpos : 0 < cardH (m + 1) S k ℓ := by
      rw [← card_setH]; exact Finset.card_pos.mpr ⟨ω, hmem⟩
    rw [cardH_innerX1_lemma_2_5 hS (by omega) k ℓ, Nat.add_sub_cancel] at hpos
    have hkl : k + ℓ ≤ m := by
      by_contra hgt
      rw [Nat.stirlingFirst_eq_zero_of_lt (not_le.mp hgt), mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨by omega, by omega⟩
  rw [polyH_def, jointDistPoly_eq_sum_bounds (m + 1) (pat12 S) (pat21 S) m m
    (fun ω ↦ (hbound ω).1) (fun ω ↦ (hbound ω).2)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← cardH_def, cardH_innerX1_lemma_2_5 hS (by omega) k ℓ, ← MvPolynomial.C_eq_natCast,
    Nat.cast_id]

end Papers.arxiv_2506_23148
