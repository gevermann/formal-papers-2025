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

public import Papers.arxiv_2506_23148.TypeOneWilf

/-!
# Section 5.2: Recurrence Relations for Pairs `X^(4)_6` and `Y^(4)_6`

Formalizes Section 5.2 (Table 9 and Theorem 5.6) of Lv and Zhang (`arXiv:2506.23148`):

- Partition of `𝒯(n, k, ℓ)` on `X^(4)_6` into `T^{(1)}_{n, k, ℓ}` (`π_n = 1`, i.e.
  `π (Fin.last m) = 0`) and `T^{(2)}_{n, k, ℓ}` (`π_n ≠ 1`, i.e. `π (Fin.last m) ≠ 0`), with
  generating polynomials `polyT1`, `polyT2`, and `polyTℤ` over `ℤ[x, y]`.
- Proof of Eq. (6) (`polyTℤ = polyT1 + polyT2`), Eq. (7) (`polyT1 (m + 1) = m!`), largest-element
  insertion recurrence Eq. (8) for `polyT2`, and combined recurrence Eq. (9) for
  `polyTℤ n (shadingX4 6)`.
- Verification that `polyTℤ n (shadingX1 9)` satisfies the same recurrence Eq. (9) and initial
  values, establishing shared joint distribution of `X^(4)_6` and `Y^(4)_6` with
  `{X^(1)_9..18, Y^(1)_9..18}` as well as joint equidistribution of `X^(4)_6` and `Y^(4)_6`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Section 5.2 definitions: `polyTℤ`, `setT1`, `setT2`, `polyT1`, `polyT2` -/

/-- Bivariate generating polynomial `T_n(x, y)` mapped to `ℤ[x, y]` for subtraction-bearing
recurrence relations (Section 5.2, Eqs. (6)–(9)). -/
noncomputable def polyTℤ (n : ℕ) (R : Finset (ℕ × ℕ)) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.map Int.ofNatHom (polyT n R)

theorem polyTℤ_def (n : ℕ) (R : Finset (ℕ × ℕ)) :
    polyTℤ n R = MvPolynomial.map Int.ofNatHom (polyT n R) := by rfl

theorem polyTℤ_eq_sum (n : ℕ) (R : Finset (ℕ × ℕ)) :
    polyTℤ n R =
      ∑ π : Equiv.Perm (Fin n),
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ π.meshCount (pat123 R) *
          MvPolynomial.X 1 ^ π.meshCount (pat132 R) := by
  rw [polyTℤ_def, polyT_def, jointDistPoly_def, map_sum]
  simp [MvPolynomial.map_X]

/-- Subset `T^{(1)}_{n, k, ℓ}` of `𝒯(n, k, ℓ)` on `X^(4)_6` consisting of permutations whose last
entry is the minimum element (`π_n = 1` in `1`-indexed notation, i.e. `π (Fin.last m) = 0`). -/
def setT1 : (n : ℕ) → ℕ → ℕ → Finset (Equiv.Perm (Fin n))
  | 0, _, _ => ∅
  | m + 1, k, ℓ => (setT (m + 1) (shadingX4 6) k ℓ).filter (fun π ↦ π (Fin.last m) = 0)

/-- Subset `T^{(2)}_{n, k, ℓ}` of `𝒯(n, k, ℓ)` on `X^(4)_6` consisting of permutations whose last
entry is not the minimum element (`π_n ≠ 1` in `1`-indexed notation, i.e. `π (Fin.last m) ≠ 0`). -/
def setT2 : (n : ℕ) → ℕ → ℕ → Finset (Equiv.Perm (Fin n))
  | 0, k, ℓ => setT 0 (shadingX4 6) k ℓ
  | m + 1, k, ℓ => (setT (m + 1) (shadingX4 6) k ℓ).filter (fun π ↦ π (Fin.last m) ≠ 0)

theorem setT1_succ (m k ℓ : ℕ) :
    setT1 (m + 1) k ℓ =
      (setT (m + 1) (shadingX4 6) k ℓ).filter (fun π ↦ π (Fin.last m) = 0) := by rfl

theorem setT2_succ (m k ℓ : ℕ) :
    setT2 (m + 1) k ℓ =
      (setT (m + 1) (shadingX4 6) k ℓ).filter (fun π ↦ π (Fin.last m) ≠ 0) := by rfl

@[simp] theorem mem_setT1_succ {m k ℓ : ℕ} {π : Equiv.Perm (Fin (m + 1))} :
    π ∈ setT1 (m + 1) k ℓ ↔ π ∈ setT (m + 1) (shadingX4 6) k ℓ ∧ π (Fin.last m) = 0 := by
  simp [setT1]

@[simp] theorem mem_setT2_succ {m k ℓ : ℕ} {π : Equiv.Perm (Fin (m + 1))} :
    π ∈ setT2 (m + 1) k ℓ ↔ π ∈ setT (m + 1) (shadingX4 6) k ℓ ∧ π (Fin.last m) ≠ 0 := by
  simp [setT2]

theorem card_setT_eq_card_setT1_add_card_setT2 (n k ℓ : ℕ) :
    (setT n (shadingX4 6) k ℓ).card = (setT1 n k ℓ).card + (setT2 n k ℓ).card := by
  cases n with
  | zero => simp [setT1, setT2]
  | succ m =>
    rw [setT1_succ, setT2_succ]
    exact (Finset.card_filter_add_card_filter_not
      (s := setT (m + 1) (shadingX4 6) k ℓ) (fun π ↦ π (Fin.last m) = 0)).symm

/-- Generating polynomial `T^{(1)}_n(x, y)` over `ℤ[x, y]` for `X^(4)_6` (`π_n = 1`). -/
noncomputable def polyT1 : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 0
  | m + 1 =>
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) = 0),
      MvPolynomial.X 0 ^ π.meshCount (pat123 (shadingX4 6)) *
        MvPolynomial.X 1 ^ π.meshCount (pat132 (shadingX4 6))

/-- Generating polynomial `T^{(2)}_n(x, y)` over `ℤ[x, y]` for `X^(4)_6` (`π_n ≠ 1`). -/
noncomputable def polyT2 : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 1
  | m + 1 =>
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) ≠ 0),
      MvPolynomial.X 0 ^ π.meshCount (pat123 (shadingX4 6)) *
        MvPolynomial.X 1 ^ π.meshCount (pat132 (shadingX4 6))

theorem polyT1_succ (m : ℕ) :
    polyT1 (m + 1) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) = 0),
        MvPolynomial.X 0 ^ π.meshCount (pat123 (shadingX4 6)) *
          MvPolynomial.X 1 ^ π.meshCount (pat132 (shadingX4 6)) := by rfl

theorem polyT2_succ (m : ℕ) :
    polyT2 (m + 1) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) ≠ 0),
        MvPolynomial.X 0 ^ π.meshCount (pat123 (shadingX4 6)) *
          MvPolynomial.X 1 ^ π.meshCount (pat132 (shadingX4 6)) := by rfl

private lemma coeff_X_pow_mul_X_pow_int (a b k ℓ : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a * MvPolynomial.X 1 ^ b).coeff
        (Finsupp.single 0 k + Finsupp.single 1 ℓ) =
      if a = k ∧ b = ℓ then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 k + Finsupp.single 1 ℓ ↔ a = k ∧ b = ℓ := by
    constructor
    · intro h
      exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp [hiff]

@[simp] theorem coeff_polyT1_succ (m k ℓ : ℕ) :
    (polyT1 (m + 1)).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
      ((setT1 (m + 1) k ℓ).card : ℤ) := by
  rw [polyT1_succ, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_pow_mul_X_pow_int]
  rw [Finset.sum_boole, setT1_succ]
  congr 2
  ext π
  simp [and_comm]

@[simp] theorem coeff_polyT2_succ (m k ℓ : ℕ) :
    (polyT2 (m + 1)).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
      ((setT2 (m + 1) k ℓ).card : ℤ) := by
  rw [polyT2_succ, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_pow_mul_X_pow_int]
  rw [Finset.sum_boole, setT2_succ]
  congr 2
  ext π
  simp [and_comm]

/-- **Section 5.2, Eq. (6) (`T_n=T1+T2-pair 18`)**: `T_n(x, y) = T^{(1)}_n(x, y) + T^{(2)}_n(x, y)`
for `X^(4)_6`. -/
theorem polyTℤ_eq_polyT1_add_polyT2 (m : ℕ) :
    polyTℤ (m + 1) (shadingX4 6) = polyT1 (m + 1) + polyT2 (m + 1) := by
  rw [polyTℤ_eq_sum, polyT1_succ, polyT2_succ]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) = 0) _).symm

/-! ### Largest-element insertion on `Equiv.Perm` and length-3 occurrence preservation -/

private def insertMaxPerm {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' (Fin.last n)).symm)

private lemma insertMaxPerm_self {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertMaxPerm p τ p = Fin.last n := by
  simp [insertMaxPerm, finSuccEquiv'_at]

private lemma insertMaxPerm_succAbove {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (j : Fin n) :
    insertMaxPerm p τ (p.succAbove j) = (τ j).castSucc := by
  simp [insertMaxPerm, finSuccEquiv'_succAbove]

private lemma insertMaxPerm_lt_last_of_ne {n : ℕ} {p t : Fin (n + 1)} (τ : Equiv.Perm (Fin n))
    (ht : t ≠ p) :
    insertMaxPerm p τ t < Fin.last n := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
  rw [insertMaxPerm_succAbove]
  exact Fin.castSucc_lt_last (τ j)

private lemma insertMaxPerm_bijective (n : ℕ) :
    Function.Bijective (fun x : Fin (n + 1) × Equiv.Perm (Fin n) ↦ insertMaxPerm x.1 x.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ h
    dsimp only at h
    have hp : p₁ = p₂ := by
      have h1 : insertMaxPerm p₁ τ₁ p₁ = Fin.last n := insertMaxPerm_self p₁ τ₁
      have h2 : insertMaxPerm p₂ τ₂ p₂ = Fin.last n := insertMaxPerm_self p₂ τ₂
      rw [h] at h1
      exact (insertMaxPerm p₂ τ₂).injective (h1.trans h2.symm)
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

private lemma succAbove_last_of_ne_last {m : ℕ} {p : Fin (m + 2)} (hp : p ≠ Fin.last (m + 1)) :
    p.succAbove (Fin.last m) = Fin.last (m + 1) := by
  have hp_lt : p.val ≤ m := by
    have := p.isLt
    have : p.val ≠ m + 1 := fun h ↦ hp (Fin.ext h)
    omega
  ext
  rw [Fin.succAbove]
  have hnot : ¬ ((Fin.last m).castSucc < p) := by
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega
  simp [hnot]

private lemma insertMaxPerm_apply_last_eq_zero_iff {m : ℕ} (p : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 1))) :
    insertMaxPerm p τ (Fin.last (m + 1)) = 0 ↔
      p ≠ Fin.last (m + 1) ∧ τ (Fin.last m) = 0 := by
  by_cases hp : p = Fin.last (m + 1)
  · subst hp
    rw [insertMaxPerm_self]
    have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [hne]
  · have hlast : insertMaxPerm p τ (Fin.last (m + 1)) = (τ (Fin.last m)).castSucc := by
      rw [← succAbove_last_of_ne_last hp, insertMaxPerm_succAbove]
    rw [hlast]
    exact ⟨fun h ↦ ⟨hp, Fin.ext (by simpa using congrArg Fin.val h)⟩,
      fun ⟨_, h⟩ ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma boxCoord_triple_insertMaxPerm_succAbove {n : ℕ} (p : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) {i' u' v' t' : Fin n}
    (hiu : i' < u') (huv : u' < v') (hτ : τ i' < min (τ u') (τ v')) :
    boxCoord {p.succAbove i', p.succAbove u', p.succAbove v'} (insertMaxPerm p τ)
        (p.succAbove t') =
      boxCoord {i', u', v'} τ t' := by
  have hiu' : p.succAbove i' < p.succAbove u' := p.succAbove_lt_succAbove_iff.mpr hiu
  have huv' : p.succAbove u' < p.succAbove v' := p.succAbove_lt_succAbove_iff.mpr huv
  have hπ : insertMaxPerm p τ (p.succAbove i') <
      min (insertMaxPerm p τ (p.succAbove u')) (insertMaxPerm p τ (p.succAbove v')) := by
    simp only [insertMaxPerm_succAbove, lt_min_iff, Fin.castSucc_lt_castSucc_iff]
    exact ⟨(lt_min_iff.mp hτ).1, (lt_min_iff.mp hτ).2⟩
  rw [boxCoord_triple (insertMaxPerm p τ) hiu' huv' hπ, boxCoord_triple τ hiu huv hτ]
  simp only [p.succAbove_le_succAbove_iff, insertMaxPerm_succAbove, Fin.castSucc_le_castSucc_iff]
  have hmin : ((τ t').castSucc ≤ min (τ u').castSucc (τ v').castSucc) ↔
      (τ t' ≤ min (τ u') (τ v')) := by
    rw [le_min_iff, le_min_iff, Fin.castSucc_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
  have hmax : ((τ t').castSucc ≤ max (τ u').castSucc (τ v').castSucc) ↔
      (τ t' ≤ max (τ u') (τ v')) := by
    rw [le_max_iff, le_max_iff, Fin.castSucc_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
  simp only [hmin, hmax]

private lemma boxCoord_triple_insertMaxPerm_self_snd {n : ℕ} (p : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) {i' u' v' : Fin n}
    (hiu : i' < u') (huv : u' < v') (hτ : τ i' < min (τ u') (τ v')) :
    (boxCoord {p.succAbove i', p.succAbove u', p.succAbove v'} (insertMaxPerm p τ) p).2 = 3 := by
  have hiu' : p.succAbove i' < p.succAbove u' := p.succAbove_lt_succAbove_iff.mpr hiu
  have huv' : p.succAbove u' < p.succAbove v' := p.succAbove_lt_succAbove_iff.mpr huv
  have hπ : insertMaxPerm p τ (p.succAbove i') <
      min (insertMaxPerm p τ (p.succAbove u')) (insertMaxPerm p τ (p.succAbove v')) := by
    simp only [insertMaxPerm_succAbove, lt_min_iff, Fin.castSucc_lt_castSucc_iff]
    exact ⟨(lt_min_iff.mp hτ).1, (lt_min_iff.mp hτ).2⟩
  rw [boxCoord_triple (insertMaxPerm p τ) hiu' huv' hπ]
  simp only [insertMaxPerm_self, insertMaxPerm_succAbove]
  have h0 : ¬ (Fin.last n ≤ (τ i').castSucc) := not_le_of_gt (Fin.castSucc_lt_last _)
  have h1 : ¬ (Fin.last n ≤ min (τ u').castSucc (τ v').castSucc) :=
    not_le_of_gt (min_le_max.trans_lt (max_lt (Fin.castSucc_lt_last _) (Fin.castSucc_lt_last _)))
  have h2 : ¬ (Fin.last n ≤ max (τ u').castSucc (τ v').castSucc) :=
    not_le_of_gt (max_lt (Fin.castSucc_lt_last _) (Fin.castSucc_lt_last _))
  simp [h0, h1, h2]

private lemma notMem_shadingX4_six_of_snd_eq_three {b : ℕ × ℕ} (hx : b.1 ≤ 3) (hy : b.2 = 3) :
    b ∉ shadingX4 6 := by
  rcases b with ⟨x, y⟩
  dsimp at hx hy
  subst hy
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private lemma isOcc123_insertMaxPerm_succAbove_iff {n : ℕ} (p : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (i' u' v' : Fin n) :
    IsOcc123 (shadingX4 6) (insertMaxPerm p τ)
        (p.succAbove i') (p.succAbove u') (p.succAbove v') ↔
      IsOcc123 (shadingX4 6) τ i' u' v' := by
  rw [isOcc123_def, isOcc123_def]
  simp only [p.succAbove_lt_succAbove_iff, insertMaxPerm_succAbove, Fin.castSucc_lt_castSucc_iff]
  refine and_congr_right fun hiu ↦ and_congr_right fun huv ↦
    and_congr_right fun hτiu ↦ and_congr_right fun hτuv ↦ ?_
  have hτmin : τ i' < min (τ u') (τ v') := lt_min hτiu (hτiu.trans hτuv)
  constructor
  · intro hno t' hti htu htv
    rw [← boxCoord_triple_insertMaxPerm_succAbove p τ hiu huv hτmin]
    exact hno (p.succAbove t') (fun h ↦ hti (Fin.succAbove_right_injective h))
      (fun h ↦ htu (Fin.succAbove_right_injective h))
      (fun h ↦ htv (Fin.succAbove_right_injective h))
  · intro hno t hti htu htv
    by_cases htp : t = p
    · subst htp
      have hsnd := boxCoord_triple_insertMaxPerm_self_snd t τ hiu huv hτmin
      have hfst : (boxCoord {t.succAbove i', t.succAbove u', t.succAbove v'}
          (insertMaxPerm t τ) t).1 ≤ 3 :=
        (boxCoord_fst_le_card _ _ _).trans ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      exact notMem_shadingX4_six_of_snd_eq_three hfst hsnd
    · obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq htp
      rw [boxCoord_triple_insertMaxPerm_succAbove p τ hiu huv hτmin]
      exact hno t' (fun h ↦ hti (h ▸ rfl)) (fun h ↦ htu (h ▸ rfl)) (fun h ↦ htv (h ▸ rfl))

private lemma isOcc132_insertMaxPerm_succAbove_iff {n : ℕ} (p : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (i' u' v' : Fin n) :
    IsOcc132 (shadingX4 6) (insertMaxPerm p τ)
        (p.succAbove i') (p.succAbove u') (p.succAbove v') ↔
      IsOcc132 (shadingX4 6) τ i' u' v' := by
  rw [isOcc132_def, isOcc132_def]
  simp only [p.succAbove_lt_succAbove_iff, insertMaxPerm_succAbove, Fin.castSucc_lt_castSucc_iff]
  refine and_congr_right fun hiu ↦ and_congr_right fun huv ↦
    and_congr_right fun hτiv ↦ and_congr_right fun hτvu ↦ ?_
  have hτmin : τ i' < min (τ u') (τ v') := lt_min (hτiv.trans hτvu) hτiv
  constructor
  · intro hno t' hti htu htv
    rw [← boxCoord_triple_insertMaxPerm_succAbove p τ hiu huv hτmin]
    exact hno (p.succAbove t') (fun h ↦ hti (Fin.succAbove_right_injective h))
      (fun h ↦ htu (Fin.succAbove_right_injective h))
      (fun h ↦ htv (Fin.succAbove_right_injective h))
  · intro hno t hti htu htv
    by_cases htp : t = p
    · subst htp
      have hsnd := boxCoord_triple_insertMaxPerm_self_snd t τ hiu huv hτmin
      have hfst : (boxCoord {t.succAbove i', t.succAbove u', t.succAbove v'}
          (insertMaxPerm t τ) t).1 ≤ 3 :=
        (boxCoord_fst_le_card _ _ _).trans ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      exact notMem_shadingX4_six_of_snd_eq_three hfst hsnd
    · obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq htp
      rw [boxCoord_triple_insertMaxPerm_succAbove p τ hiu huv hτmin]
      exact hno t' (fun h ↦ hti (h ▸ rfl)) (fun h ↦ htu (h ▸ rfl)) (fun h ↦ htv (h ▸ rfl))

private lemma card_occ123_away_insertMaxPerm {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    #{q ∈ occ123Finset (shadingX4 6) (insertMaxPerm p τ) |
        q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p} =
      #(occ123Finset (shadingX4 6) τ) := by
  symm
  refine Finset.card_bij (fun q _ ↦ (p.succAbove q.1, p.succAbove q.2.1, p.succAbove q.2.2))
    (fun q hq ↦ Finset.mem_filter.mpr ⟨mem_occ123Finset.mpr
      ((isOcc123_insertMaxPerm_succAbove_iff p τ q.1 q.2.1 q.2.2).mpr (mem_occ123Finset.mp hq)),
      p.succAbove_ne q.1, p.succAbove_ne q.2.1, p.succAbove_ne q.2.2⟩)
    (fun q₁ _ q₂ _ h ↦ Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj h).1)
      (Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Fin.succAbove_right_injective (Prod.mk.inj (Prod.mk.inj h).2).2)))
    fun ⟨i, u, v⟩ hq ↦ ?_
  rcases Finset.mem_filter.mp hq with ⟨hocc, hip, hup, hvp⟩
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hip
  obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hup
  obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hvp
  exact ⟨(i', u', v'), mem_occ123Finset.mpr
    ((isOcc123_insertMaxPerm_succAbove_iff p τ i' u' v').mp (mem_occ123Finset.mp hocc)), rfl⟩

private lemma card_occ132_away_insertMaxPerm {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    #{q ∈ occ132Finset (shadingX4 6) (insertMaxPerm p τ) |
        q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p} =
      #(occ132Finset (shadingX4 6) τ) := by
  symm
  refine Finset.card_bij (fun q _ ↦ (p.succAbove q.1, p.succAbove q.2.1, p.succAbove q.2.2))
    (fun q hq ↦ Finset.mem_filter.mpr ⟨mem_occ132Finset.mpr
      ((isOcc132_insertMaxPerm_succAbove_iff p τ q.1 q.2.1 q.2.2).mpr (mem_occ132Finset.mp hq)),
      p.succAbove_ne q.1, p.succAbove_ne q.2.1, p.succAbove_ne q.2.2⟩)
    (fun q₁ _ q₂ _ h ↦ Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj h).1)
      (Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Fin.succAbove_right_injective (Prod.mk.inj (Prod.mk.inj h).2).2)))
    fun ⟨i, u, v⟩ hq ↦ ?_
  rcases Finset.mem_filter.mp hq with ⟨hocc, hip, hup, hvp⟩
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hip
  obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hup
  obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hvp
  exact ⟨(i', u', v'), mem_occ132Finset.mpr
    ((isOcc132_insertMaxPerm_succAbove_iff p τ i' u' v').mp (mem_occ132Finset.mp hocc)), rfl⟩

/-! ### Proof of Eq. (7) (`recur-T1-pair 18`) -/

private lemma meshOccCount_eq_zero_of_apply_last_eq_zero {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hlast : π (Fin.last m) = 0) :
    π.meshCount (pat123 (shadingX4 6)) = 0 ∧
      π.meshCount (pat132 (shadingX4 6)) = 0 := by
  have hno_triple : ∀ i u v : Fin (m + 1), i < u → u < v → π i < min (π u) (π v) →
      (∀ t : Fin (m + 1), t ≠ i → t ≠ u → t ≠ v →
        boxCoord {i, u, v} π t ∉ shadingX4 6) → False := by
    intro i u v hiu huv hπmin hno
    have hv_ne : v ≠ Fin.last m := fun hv ↦ by
      rw [hv, hlast, min_eq_right (Fin.zero_le _)] at hπmin
      exact not_lt_of_ge (Fin.zero_le _) hπmin
    have hv_lt : v < Fin.last m := lt_of_le_of_ne (Fin.le_last v) hv_ne
    have hti : Fin.last m ≠ i := ne_of_gt ((hiu.trans huv).trans hv_lt)
    have htu : Fin.last m ≠ u := ne_of_gt (huv.trans hv_lt)
    have hbox : boxCoord {i, u, v} π (Fin.last m) = (3, 0) := by
      rw [boxCoord_triple π hiu huv hπmin]
      have h1 : ¬ (Fin.last m ≤ i) := not_le_of_gt ((hiu.trans huv).trans hv_lt)
      have h2 : ¬ (Fin.last m ≤ u) := not_le_of_gt (huv.trans hv_lt)
      have h3 : ¬ (Fin.last m ≤ v) := not_le_of_gt hv_lt
      have h4 : π (Fin.last m) ≤ π i := hlast ▸ Fin.zero_le _
      simp [h1, h2, h3, h4]
    apply hno (Fin.last m) hti htu hv_ne.symm
    rw [hbox]
    decide
  rw [meshOccCount_pat123_eq_card, meshOccCount_pat132_eq_card, Finset.card_eq_zero,
    Finset.card_eq_zero]
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, u, v⟩ h ↦ ?_,
    Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, u, v⟩ h ↦ ?_⟩
  · rcases (isOcc123_def _ _ _ _ _).mp (mem_occ123Finset.mp h) with ⟨hiu, huv, h1, h2, hno⟩
    exact hno_triple i u v hiu huv (lt_min h1 (h1.trans h2)) hno
  · rcases (isOcc132_def _ _ _ _ _).mp (mem_occ132Finset.mp h) with ⟨hiu, huv, h1, h2, hno⟩
    exact hno_triple i u v hiu huv (lt_min (h1.trans h2) h1) hno

private lemma card_filter_apply_last_eq_zero (m : ℕ) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) = 0)).card =
      m.factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hbij : (Finset.univ.filter
        (fun π : Equiv.Perm (Fin (m + 2)) ↦ π (Fin.last (m + 1)) = 0)).card =
        ((Finset.univ.erase (Fin.last (m + 1))) ×ˢ
          Finset.univ.filter
            (fun τ : Equiv.Perm (Fin (m + 1)) ↦ τ (Fin.last m) = 0)).card := by
      symm
      refine Finset.card_bij (fun x _ ↦ insertMaxPerm x.1 x.2)
        (fun x hx ↦ ?_)
        (fun x₁ _ x₂ _ h ↦ (insertMaxPerm_bijective (m + 1)).1 h)
        fun π hπ ↦ ?_
      · rcases Finset.mem_product.mp hx with ⟨hp, hτ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (insertMaxPerm_apply_last_eq_zero_iff x.1 x.2).mpr
            ⟨(Finset.mem_erase.mp hp).1, (Finset.mem_filter.mp hτ).2⟩⟩
      · obtain ⟨⟨p, τ⟩, rfl⟩ := (insertMaxPerm_bijective (m + 1)).2 π
        have hcond := (insertMaxPerm_apply_last_eq_zero_iff p τ).mp (Finset.mem_filter.mp hπ).2
        exact ⟨(p, τ), Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hcond.1, Finset.mem_univ _⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩⟩, rfl⟩
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ih, Nat.factorial_succ]

/-- **Section 5.2, Eq. (7) (`recur-T1-pair 18`)**: `T^{(1)}_{m+1}(x, y) = m!` for `X^(4)_6`. -/
theorem polyT1_eq_factorial (m : ℕ) :
    polyT1 (m + 1) = (m.factorial : MvPolynomial (Fin 2) ℤ) := by
  rw [polyT1_succ]
  have hcongr : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) = 0),
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
          π.meshCount (pat123 (shadingX4 6)) *
        MvPolynomial.X 1 ^ π.meshCount (pat132 (shadingX4 6)) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m) = 0),
        (1 : MvPolynomial (Fin 2) ℤ) := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rcases meshOccCount_eq_zero_of_apply_last_eq_zero (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
    rw [h1, h2, pow_zero, pow_zero, mul_one]
  rw [hcongr, Finset.sum_const, card_filter_apply_last_eq_zero, nsmul_one]

/-! ### Touching-`p` occurrence analysis and Eq. (8) (`recur-T2-pair 18`) -/

private lemma eq_last_two_of_occ_insertMaxPerm {m : ℕ} {p i u v : Fin (m + 3)}
    (τ : Equiv.Perm (Fin (m + 2))) (hiu : i < u) (huv : u < v)
    (hπmin : insertMaxPerm p τ i < min (insertMaxPerm p τ u) (insertMaxPerm p τ v))
    (hp : u = p ∨ v = p)
    (hno : ∀ t : Fin (m + 3), t ≠ i → t ≠ u → t ≠ v →
      boxCoord {i, u, v} (insertMaxPerm p τ) t ∉ shadingX4 6) :
    u = ⟨m + 1, by omega⟩ ∧ v = Fin.last (m + 2) := by
  have hmax : max (insertMaxPerm p τ u) (insertMaxPerm p τ v) = Fin.last (m + 2) := by
    rcases hp with rfl | rfl
    · rw [insertMaxPerm_self, max_eq_left (Fin.le_last _)]
    · rw [insertMaxPerm_self, max_eq_right (Fin.le_last _)]
  have hno_gt_u : ∀ t : Fin (m + 3), u < t → t ≠ v → False := by
    intro t hut htv
    have hti : t ≠ i := ne_of_gt (hiu.trans hut)
    have htu : t ≠ u := ne_of_gt hut
    have htp : t ≠ p := by rcases hp with rfl | rfl <;> assumption
    have htlt : insertMaxPerm p τ t < Fin.last (m + 2) := insertMaxPerm_lt_last_of_ne τ htp
    apply hno t hti htu htv
    rw [boxCoord_triple (insertMaxPerm p τ) hiu huv hπmin, hmax]
    have hx1 : ¬ (t ≤ i) := not_le_of_gt (hiu.trans hut)
    have hx2 : ¬ (t ≤ u) := not_le_of_gt hut
    have hy3 : insertMaxPerm p τ t ≤ Fin.last (m + 2) := htlt.le
    simp only [hx1, hx2, hy3, ↓reduceIte]
    split_ifs <;> decide
  have hv_eq : v = Fin.last (m + 2) := by
    by_contra hv_ne
    have hv_lt : v < Fin.last (m + 2) := lt_of_le_of_ne (Fin.le_last v) hv_ne
    exact hno_gt_u (Fin.last (m + 2)) (huv.trans hv_lt) (Ne.symm hv_ne)
  subst hv_eq
  refine ⟨?_, rfl⟩
  have hu_le : u.val ≤ m + 1 := by
    have : u.val < m + 2 := huv
    omega
  by_contra hu_ne
  have hu_lt : u.val < m + 1 := by
    have : u.val ≠ m + 1 := fun h ↦ hu_ne (Fin.ext h)
    omega
  let t : Fin (m + 3) := ⟨m + 1, by omega⟩
  have htval : t.val = m + 1 := rfl
  exact hno_gt_u t (Fin.lt_def.mpr (by omega))
    (fun h ↦ by have := congrArg Fin.val h; simp [htval] at this)

private lemma exists_unique_occ_of_last_ne_zero {m : ℕ} {p : Fin (m + 3)}
    {τ : Equiv.Perm (Fin (m + 2))} (hτ : τ (Fin.last (m + 1)) ≠ 0) :
    let u₀ : Fin (m + 3) := ⟨m + 1, by omega⟩
    let v₀ : Fin (m + 3) := Fin.last (m + 2)
    (p = v₀ → ∃ i₀ : Fin (m + 3), ∀ i : Fin (m + 3),
        IsOcc123 (shadingX4 6) (insertMaxPerm p τ) i u₀ v₀ ↔ i = i₀) ∧
    (p = u₀ → ∃ i₀ : Fin (m + 3), ∀ i : Fin (m + 3),
        IsOcc132 (shadingX4 6) (insertMaxPerm p τ) i u₀ v₀ ↔ i = i₀) := by
  intro u₀ v₀
  have hu₀val : u₀.val = m + 1 := rfl
  have hv₀val : v₀.val = m + 2 := rfl
  have huv₀ : u₀ < v₀ := Fin.lt_def.mpr (by omega)
  let w : Fin (m + 3) := (τ (Fin.last (m + 1))).castSucc
  have hw_pos : (0 : Fin (m + 3)) < w := by
    have hpos : (0 : Fin (m + 2)) < τ (Fin.last (m + 1)) := Fin.pos_of_ne_zero hτ
    exact Fin.lt_def.mpr hpos
  have hcand_ne : ∀ hp_ge : m + 1 ≤ p.val,
      (Finset.univ.filter
        (fun s : Fin (m + 3) ↦ s < u₀ ∧ insertMaxPerm p τ s < w)).Nonempty := by
    intro hp_ge
    let z' : Fin (m + 2) := τ.symm 0
    have hz'_ne : z' ≠ Fin.last (m + 1) := fun h ↦
      hτ ((congrArg τ h).symm.trans (τ.apply_symm_apply 0))
    have hz'_lt : z'.val < m + 1 := by
      have := z'.isLt
      have : z'.val ≠ m + 1 := fun h ↦ hz'_ne (Fin.ext h)
      omega
    have hsucc : p.succAbove z' = z'.castSucc := by
      ext
      rw [Fin.succAbove]
      have hlt : z'.castSucc < p := Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)
      simp [hlt]
    refine ⟨p.succAbove z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [hsucc, Fin.lt_def, Fin.val_castSucc, hu₀val]; exact hz'_lt
    · rw [insertMaxPerm_succAbove, τ.apply_symm_apply]
      exact hw_pos
  have hcommon : m + 1 ≤ p.val → ∀ (q : Fin (m + 3)),
      q = p.succAbove (Fin.last (m + 1)) → ({u₀, v₀} : Finset (Fin (m + 3))) = {p, q} →
      min (insertMaxPerm p τ u₀) (insertMaxPerm p τ v₀) = w →
      max (insertMaxPerm p τ u₀) (insertMaxPerm p τ v₀) = v₀ →
      ∃ i₀ : Fin (m + 3), ∀ i : Fin (m + 3),
        (i < u₀ ∧ insertMaxPerm p τ i < w ∧
          (∀ t : Fin (m + 3), t ≠ i → t ≠ u₀ → t ≠ v₀ →
            boxCoord {i, u₀, v₀} (insertMaxPerm p τ) t ∉ shadingX4 6)) ↔ i = i₀ := by
    intro hp_ge q hq hset hmin hmax
    let S := Finset.univ.filter (fun s : Fin (m + 3) ↦ s < u₀ ∧ insertMaxPerm p τ s < w)
    let i₀ : Fin (m + 3) := S.min' (hcand_ne hp_ge)
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S (hcand_ne hp_ge)
    rcases (Finset.mem_filter.mp hi₀_mem).2 with ⟨hi₀_lt_u, hi₀_lt_w⟩
    refine ⟨i₀, fun i ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨hiu, hiw, hno⟩
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu, hiw⟩
      have hi₀_le : i₀ ≤ i := Finset.min'_le S i hi_mem
      rcases eq_or_lt_of_le hi₀_le with rfl | hlt
      · rfl
      · exfalso
        have hti : i₀ ≠ i := ne_of_lt hlt
        have htu : i₀ ≠ u₀ := ne_of_lt hi₀_lt_u
        have htv : i₀ ≠ v₀ := ne_of_lt (hi₀_lt_u.trans huv₀)
        have hπmin : insertMaxPerm p τ i < min (insertMaxPerm p τ u₀) (insertMaxPerm p τ v₀) :=
          hmin.symm ▸ hiw
        apply hno i₀ hti htu htv
        rw [boxCoord_triple (insertMaxPerm p τ) hiu huv₀ hπmin, hmin]
        simp only [hlt.le, hi₀_lt_w.le, ↓reduceIte]
        split_ifs <;> decide
    · rintro rfl
      refine ⟨hi₀_lt_u, hi₀_lt_w, fun t hti htu htv ↦ ?_⟩
      have ht_lt_u : t < u₀ := by
        have htlt := t.isLt
        have h1 : t.val ≠ m + 1 := fun h ↦ htu (Fin.ext (h.trans hu₀val.symm))
        have h2 : t.val ≠ m + 2 := fun h ↦ htv (Fin.ext (h.trans hv₀val.symm))
        exact Fin.lt_def.mpr (by omega)
      have hπmin : insertMaxPerm p τ i₀ < min (insertMaxPerm p τ u₀) (insertMaxPerm p τ v₀) :=
        hmin.symm ▸ hi₀_lt_w
      rcases lt_or_gt_of_ne hti with hlt | hgt
      · have hnot_lt_w : ¬ (insertMaxPerm p τ t < w) := fun htw ↦
          not_le_of_gt hlt (Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ht_lt_u, htw⟩))
        have htq : t ≠ q := fun h ↦ by
          have hqmem : q ∈ ({u₀, v₀} : Finset (Fin (m + 3))) :=
            hset ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self q))
          rcases Finset.mem_insert.mp hqmem with hqu | hqv
          · exact htu (h.trans hqu)
          · exact htv (h.trans (Finset.mem_singleton.mp hqv))
        have hπq : insertMaxPerm p τ q = w := by rw [hq, insertMaxPerm_succAbove]
        have hne_w : insertMaxPerm p τ t ≠ w := fun h ↦
          htq ((insertMaxPerm p τ).injective (h.trans hπq.symm))
        have hnle_w : ¬ (insertMaxPerm p τ t ≤ w) := fun hle ↦
          hnot_lt_w (lt_of_le_of_ne hle hne_w)
        have hnle_i₀ : ¬ (insertMaxPerm p τ t ≤ insertMaxPerm p τ i₀) := fun hle ↦
          hnle_w (hle.trans hi₀_lt_w.le)
        have hle_v₀ : insertMaxPerm p τ t ≤ v₀ := Fin.le_last _
        rw [boxCoord_triple (insertMaxPerm p τ) hi₀_lt_u huv₀ hπmin, hmin, hmax]
        simp only [hlt.le, hnle_i₀, hnle_w, hle_v₀, ↓reduceIte]
        decide
      · have hnle_pos : ¬ (t ≤ i₀) := not_le_of_gt hgt
        rw [boxCoord_triple (insertMaxPerm p τ) hi₀_lt_u huv₀ hπmin]
        simp only [hnle_pos, ht_lt_u.le, ↓reduceIte]
        split_ifs <;> decide
  constructor
  · rintro rfl
    have hsucc_u₀ : v₀.succAbove (Fin.last (m + 1)) = u₀ := by
      ext
      rw [Fin.succAbove]
      have hlt : (Fin.last (m + 1)).castSucc < v₀ :=
        Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_last, hv₀val]; omega)
      simp [hlt, hu₀val]
    have hπu : insertMaxPerm v₀ τ u₀ = w := by rw [← hsucc_u₀, insertMaxPerm_succAbove]
    have hπv : insertMaxPerm v₀ τ v₀ = v₀ := insertMaxPerm_self v₀ τ
    have hw_lt : w < v₀ := Fin.castSucc_lt_last _
    obtain ⟨i₀, hi₀⟩ := hcommon (by omega) u₀ hsucc_u₀.symm (Finset.pair_comm u₀ v₀)
      (by rw [hπu, hπv, min_eq_left hw_lt.le]) (by rw [hπu, hπv, max_eq_right hw_lt.le])
    refine ⟨i₀, fun i ↦ ?_⟩
    rw [isOcc123_def, hπu, hπv]
    simp only [huv₀, hw_lt, true_and]
    exact hi₀ i
  · rintro rfl
    have hsucc_v₀ : u₀.succAbove (Fin.last (m + 1)) = v₀ :=
      succAbove_last_of_ne_last (ne_of_lt huv₀)
    have hπu : insertMaxPerm u₀ τ u₀ = v₀ := insertMaxPerm_self u₀ τ
    have hπv : insertMaxPerm u₀ τ v₀ = w := by rw [← hsucc_v₀, insertMaxPerm_succAbove]
    have hw_lt : w < v₀ := Fin.castSucc_lt_last _
    obtain ⟨i₀, hi₀⟩ := hcommon (by omega) v₀ hsucc_v₀.symm rfl
      (by rw [hπu, hπv, min_eq_right hw_lt.le]) (by rw [hπu, hπv, max_eq_left hw_lt.le])
    refine ⟨i₀, fun i ↦ ?_⟩
    rw [isOcc132_def, hπu, hπv]
    simp only [huv₀, hw_lt, true_and]
    exact hi₀ i

private lemma meshOccCount_insertMaxPerm_shadingX4_six {m : ℕ} (p : Fin (m + 3))
    (τ : Equiv.Perm (Fin (m + 2))) :
    (insertMaxPerm p τ).meshCount (pat123 (shadingX4 6)) =
      τ.meshCount (pat123 (shadingX4 6)) +
        (if τ (Fin.last (m + 1)) ≠ 0 ∧ p = Fin.last (m + 2) then 1 else 0) ∧
    (insertMaxPerm p τ).meshCount (pat132 (shadingX4 6)) =
      τ.meshCount (pat132 (shadingX4 6)) +
        (if τ (Fin.last (m + 1)) ≠ 0 ∧ p = ⟨m + 1, by omega⟩ then 1 else 0) := by
  let u₀ : Fin (m + 3) := ⟨m + 1, by omega⟩
  let v₀ : Fin (m + 3) := Fin.last (m + 2)
  have huv₀_ne : u₀ ≠ v₀ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [u₀, v₀] at this; omega
  rw [meshOccCount_pat123_eq_card, meshOccCount_pat123_eq_card,
    meshOccCount_pat132_eq_card, meshOccCount_pat132_eq_card]
  let A123 := occ123Finset (shadingX4 6) (insertMaxPerm p τ)
  let A132 := occ132Finset (shadingX4 6) (insertMaxPerm p τ)
  have hpart123 : #A123 = #{q ∈ A123 | q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p} +
      #{q ∈ A123 | ¬ (q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p)} :=
    (Finset.card_filter_add_card_filter_not (s := A123) _).symm
  have hpart132 : #A132 = #{q ∈ A132 | q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p} +
      #{q ∈ A132 | ¬ (q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p)} :=
    (Finset.card_filter_add_card_filter_not (s := A132) _).symm
  have hforce123 : ∀ i u v : Fin (m + 3), (i = p ∨ u = p ∨ v = p) →
      IsOcc123 (shadingX4 6) (insertMaxPerm p τ) i u v →
        τ (Fin.last (m + 1)) ≠ 0 ∧ p = v₀ ∧ u = u₀ ∧ v = v₀ := by
    intro i u v hp hocc
    rcases (isOcc123_def _ _ _ _ _).mp hocc with ⟨hiu, huv, h1, h2, hno⟩
    have hip : i ≠ p := by
      rintro rfl; rw [insertMaxPerm_self] at h1; exact not_lt_of_ge (Fin.le_last _) h1
    have hup : u ≠ p := by
      rintro rfl; rw [insertMaxPerm_self] at h2; exact not_lt_of_ge (Fin.le_last _) h2
    have hvp : v = p := by tauto
    rcases eq_last_two_of_occ_insertMaxPerm τ hiu huv (lt_min h1 (h1.trans h2))
      (Or.inr hvp) hno with ⟨hu, hv⟩
    have hu₀_eq : u = u₀ := hu
    have hv₀_eq : v = v₀ := hv
    have hpv₀ : p = v₀ := hvp.symm.trans hv₀_eq
    have hτ_ne : τ (Fin.last (m + 1)) ≠ 0 := by
      intro h0
      have hsucc_u₀ : v₀.succAbove (Fin.last (m + 1)) = u₀ := by
        ext; rw [Fin.succAbove]
        have hlt : (Fin.last (m + 1)).castSucc < v₀ := Fin.lt_def.mpr (by simp [v₀])
        simp [hlt, u₀]
      rw [hu₀_eq, hpv₀, ← hsucc_u₀, insertMaxPerm_succAbove, h0] at h1
      exact not_lt_of_ge (Fin.zero_le _) h1
    exact ⟨hτ_ne, hpv₀, hu₀_eq, hv₀_eq⟩
  have hforce132 : ∀ i u v : Fin (m + 3), (i = p ∨ u = p ∨ v = p) →
      IsOcc132 (shadingX4 6) (insertMaxPerm p τ) i u v →
        τ (Fin.last (m + 1)) ≠ 0 ∧ p = u₀ ∧ u = u₀ ∧ v = v₀ := by
    intro i u v hp hocc
    rcases (isOcc132_def _ _ _ _ _).mp hocc with ⟨hiu, huv, h1, h2, hno⟩
    have hip : i ≠ p := by
      rintro rfl; rw [insertMaxPerm_self] at h1; exact not_lt_of_ge (Fin.le_last _) h1
    have hvp : v ≠ p := by
      rintro rfl; rw [insertMaxPerm_self] at h2; exact not_lt_of_ge (Fin.le_last _) h2
    have hup : u = p := by tauto
    rcases eq_last_two_of_occ_insertMaxPerm τ hiu huv (lt_min (h1.trans h2) h1)
      (Or.inl hup) hno with ⟨hu, hv⟩
    have hu₀_eq : u = u₀ := hu
    have hv₀_eq : v = v₀ := hv
    have hpu₀ : p = u₀ := hup.symm.trans hu₀_eq
    have hτ_ne : τ (Fin.last (m + 1)) ≠ 0 := by
      intro h0
      have hsucc_v₀ : u₀.succAbove (Fin.last (m + 1)) = v₀ :=
        succAbove_last_of_ne_last huv₀_ne
      rw [hv₀_eq, hpu₀, ← hsucc_v₀, insertMaxPerm_succAbove, h0] at h1
      exact not_lt_of_ge (Fin.zero_le _) h1
    exact ⟨hτ_ne, hpu₀, hu₀_eq, hv₀_eq⟩
  constructor
  · change #A123 = _
    rw [hpart123, card_occ123_away_insertMaxPerm]
    congr 1
    by_cases hcond : τ (Fin.last (m + 1)) ≠ 0 ∧ p = v₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨i₀, hi₀⟩ := (exists_unique_occ_of_last_ne_zero hcond.1).1 hcond.2
      have heq : A123.filter (fun q ↦ ¬ (q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p)) = {(i₀, u₀, v₀)} := by
        ext ⟨i, u, v⟩
        simp only [A123, Finset.mem_filter, mem_occ123Finset, Finset.mem_singleton, Prod.mk.injEq]
        have hor : ¬ (i ≠ p ∧ u ≠ p ∧ v ≠ p) ↔ (i = p ∨ u = p ∨ v = p) := by tauto
        rw [hor]
        constructor
        · rintro ⟨hocc, hp'⟩
          rcases hforce123 i u v hp' hocc with ⟨_, _, rfl, rfl⟩
          exact ⟨(hi₀ i).mp hocc, rfl, rfl⟩
        · rintro ⟨hi, rfl, rfl⟩
          rw [hi]
          exact ⟨(hi₀ i₀).mpr rfl, Or.inr (Or.inr hcond.2.symm)⟩
      rw [heq, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ⟨i, u, v⟩ hocc hnot
      have hp' : i = p ∨ u = p ∨ v = p := by tauto
      rcases hforce123 i u v hp' (mem_occ123Finset.mp hocc) with ⟨hτ_ne, hpv₀, _, _⟩
      exact hcond ⟨hτ_ne, hpv₀⟩
  · change #A132 = _
    rw [hpart132, card_occ132_away_insertMaxPerm]
    congr 1
    by_cases hcond : τ (Fin.last (m + 1)) ≠ 0 ∧ p = u₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨i₀, hi₀⟩ := (exists_unique_occ_of_last_ne_zero hcond.1).2 hcond.2
      have heq : A132.filter (fun q ↦ ¬ (q.1 ≠ p ∧ q.2.1 ≠ p ∧ q.2.2 ≠ p)) = {(i₀, u₀, v₀)} := by
        ext ⟨i, u, v⟩
        simp only [A132, Finset.mem_filter, mem_occ132Finset, Finset.mem_singleton, Prod.mk.injEq]
        have hor : ¬ (i ≠ p ∧ u ≠ p ∧ v ≠ p) ↔ (i = p ∨ u = p ∨ v = p) := by tauto
        rw [hor]
        constructor
        · rintro ⟨hocc, hp'⟩
          rcases hforce132 i u v hp' hocc with ⟨_, _, rfl, rfl⟩
          exact ⟨(hi₀ i).mp hocc, rfl, rfl⟩
        · rintro ⟨hi, rfl, rfl⟩
          rw [hi]
          exact ⟨(hi₀ i₀).mpr rfl, Or.inr (Or.inl hcond.2.symm)⟩
      rw [heq, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ⟨i, u, v⟩ hocc hnot
      have hp' : i = p ∨ u = p ∨ v = p := by tauto
      rcases hforce132 i u v hp' (mem_occ132Finset.mp hocc) with ⟨hτ_ne, hpu₀, _, _⟩
      exact hcond ⟨hτ_ne, hpu₀⟩

private lemma polyT_zero (R : Finset (ℕ × ℕ)) : polyT 0 R = 1 := by
  rw [polyT_def, jointDistPoly_def]
  have hsz123 : 0 < (pat123 R).pattern.size := by rw [pattern_pat123]; decide
  have hsz132 : 0 < (pat132 R).pattern.size := by rw [pattern_pat132]; decide
  have hcongr : ∑ ω : Equiv.Perm (Fin 0),
      (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount (pat123 R) *
        MvPolynomial.X (1 : Fin 2) ^ ω.meshCount (pat132 R) : MvPolynomial (Fin 2) ℕ) =
      ∑ _ω : Equiv.Perm (Fin 0), (1 : MvPolynomial (Fin 2) ℕ) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ω.meshCount_eq_zero_of_lt (pat123 R) hsz123, ω.meshCount_eq_zero_of_lt (pat132 R) hsz132,
      pow_zero, pow_zero, mul_one]
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_zero, one_smul]

private lemma polyT_one (R : Finset (ℕ × ℕ)) : polyT 1 R = 1 := by
  rw [polyT_def, jointDistPoly_def]
  have hsz123 : 1 < (pat123 R).pattern.size := by rw [pattern_pat123]; decide
  have hsz132 : 1 < (pat132 R).pattern.size := by rw [pattern_pat132]; decide
  have hcongr : ∑ ω : Equiv.Perm (Fin 1),
      (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount (pat123 R) *
        MvPolynomial.X (1 : Fin 2) ^ ω.meshCount (pat132 R) : MvPolynomial (Fin 2) ℕ) =
      ∑ _ω : Equiv.Perm (Fin 1), (1 : MvPolynomial (Fin 2) ℕ) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ω.meshCount_eq_zero_of_lt (pat123 R) hsz123, ω.meshCount_eq_zero_of_lt (pat132 R) hsz132,
      pow_zero, pow_zero, mul_one]
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_one, one_smul]

private lemma polyT_two (R : Finset (ℕ × ℕ)) : polyT 2 R = 2 := by
  rw [polyT_def, jointDistPoly_def]
  have hsz123 : 2 < (pat123 R).pattern.size := by rw [pattern_pat123]; decide
  have hsz132 : 2 < (pat132 R).pattern.size := by rw [pattern_pat132]; decide
  have hcongr : ∑ ω : Equiv.Perm (Fin 2),
      (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount (pat123 R) *
        MvPolynomial.X (1 : Fin 2) ^ ω.meshCount (pat132 R) : MvPolynomial (Fin 2) ℕ) =
      ∑ _ω : Equiv.Perm (Fin 2), (1 : MvPolynomial (Fin 2) ℕ) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ω.meshCount_eq_zero_of_lt (pat123 R) hsz123, ω.meshCount_eq_zero_of_lt (pat132 R) hsz132,
      pow_zero, pow_zero, mul_one]
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_two, two_smul, one_add_one_eq_two]

private lemma polyT2_two : polyT2 2 = 1 := by
  have hsum : polyTℤ 2 (shadingX4 6) = polyT1 2 + polyT2 2 := polyTℤ_eq_polyT1_add_polyT2 1
  have hT2 : polyTℤ 2 (shadingX4 6) = 2 := by
    rw [polyTℤ_def, polyT_two, map_ofNat]
  have hT1 : polyT1 2 = 1 := by
    simpa using polyT1_eq_factorial 1
  rw [hT2, hT1] at hsum
  calc
    polyT2 2 = 1 + polyT2 2 - 1 := by ring
    _ = 2 - 1 := by rw [← hsum]
    _ = 1 := by ring

/-- **Section 5.2, Eq. (8) (`recur-T2-pair 18`), `m + 3` form**: largest-element insertion
recurrence for `T^{(2)}_{m+3}(x, y)`. -/
theorem polyT2_succ_succ_succ (m : ℕ) :
    polyT2 (m + 3) =
      ((m + 1 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1) *
          polyTℤ (m + 2) (shadingX4 6) +
        (-(m : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X 0 - MvPolynomial.X 1) *
          ((m + 1).factorial : MvPolynomial (Fin 2) ℤ) := by
  have hraw : polyT2 (m + 3) =
      polyT1 (m + 2) +
        ((m + 1 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1) *
          polyT2 (m + 2) := by
    have hrewrite : polyT2 (m + 3) =
        ∑ π : Equiv.Perm (Fin (m + 3)),
          if π (Fin.last (m + 2)) ≠ 0 then
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
                π.meshCount (pat123 (shadingX4 6)) *
              MvPolynomial.X 1 ^ π.meshCount (pat132 (shadingX4 6))
          else 0 := by
      rw [polyT2_succ, Finset.sum_filter]
    rw [hrewrite, ← (insertMaxEquiv (m + 2)).sum_comp, Fintype.sum_prod_type_right]
    let u₀ : Fin (m + 3) := ⟨m + 1, by omega⟩
    let v₀ : Fin (m + 3) := Fin.last (m + 2)
    have huv₀_ne : u₀ ≠ v₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [u₀, v₀] at this; omega
    have huniv : (Finset.univ : Finset (Fin (m + 3))) =
        insert v₀ (insert u₀ ((Finset.univ.erase v₀).erase u₀)) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      tauto
    have hv₀_not : v₀ ∉ insert u₀ ((Finset.univ.erase v₀).erase u₀) := by simp [huv₀_ne.symm]
    have hu₀_not : u₀ ∉ (Finset.univ.erase v₀).erase u₀ := by simp
    have hcard_rest : ((Finset.univ : Finset (Fin (m + 3))).erase v₀ |>.erase u₀).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv₀_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hinner : ∀ τ : Equiv.Perm (Fin (m + 2)),
        (∑ p : Fin (m + 3),
          if (insertMaxEquiv (m + 2) (p, τ)) (Fin.last (m + 2)) ≠ 0 then
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
                (insertMaxEquiv (m + 2) (p, τ)).meshCount (pat123 (shadingX4 6)) *
              MvPolynomial.X 1 ^
                (insertMaxEquiv (m + 2) (p, τ)).meshCount (pat132 (shadingX4 6))
          else 0) =
        (if τ (Fin.last (m + 1)) = 0 then 1
         else (m + 1 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1) *
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
              τ.meshCount (pat123 (shadingX4 6)) *
            MvPolynomial.X 1 ^ τ.meshCount (pat132 (shadingX4 6))) := by
      intro τ
      let M : MvPolynomial (Fin 2) ℤ :=
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
            τ.meshCount (pat123 (shadingX4 6)) *
          MvPolynomial.X 1 ^ τ.meshCount (pat132 (shadingX4 6))
      change (∑ p : Fin (m + 3),
        if insertMaxPerm p τ v₀ ≠ 0 then
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
              (insertMaxPerm p τ).meshCount (pat123 (shadingX4 6)) *
            MvPolynomial.X 1 ^ (insertMaxPerm p τ).meshCount (pat132 (shadingX4 6))
        else 0) = _ * M
      by_cases hτ0 : τ (Fin.last (m + 1)) = 0
      · simp only [hτ0, ↓reduceIte, one_mul]
        rw [huniv, Finset.sum_insert hv₀_not]
        have hv_ne0 : insertMaxPerm v₀ τ v₀ ≠ 0 := by
          rw [insertMaxPerm_self]
          intro h; have := congrArg Fin.val h; simp at this
        have hocc := meshOccCount_insertMaxPerm_shadingX4_six v₀ τ
        have hv_term : (if insertMaxPerm v₀ τ v₀ ≠ 0 then
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
                (insertMaxPerm v₀ τ).meshCount (pat123 (shadingX4 6)) *
              MvPolynomial.X 1 ^ (insertMaxPerm v₀ τ).meshCount (pat132 (shadingX4 6))
            else 0) = M := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hv_ne0 h, hocc.1, hocc.2]
          simp [hτ0, M]
        have hrest0 : ∑ p ∈ insert u₀ ((Finset.univ.erase v₀).erase u₀),
            (if insertMaxPerm p τ v₀ ≠ 0 then
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
                  (insertMaxPerm p τ).meshCount (pat123 (shadingX4 6)) *
                MvPolynomial.X 1 ^ (insertMaxPerm p τ).meshCount (pat132 (shadingX4 6))
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpv : p ≠ v₀ := fun h ↦ hv₀_not (h ▸ hp)
          have heq0 : insertMaxPerm p τ v₀ = 0 :=
            (insertMaxPerm_apply_last_eq_zero_iff p τ).mpr ⟨hpv, hτ0⟩
          simp [heq0]
        rw [hv_term, hrest0, add_zero]
      · simp only [hτ0, ↓reduceIte]
        have hp_term : ∀ p : Fin (m + 3),
            (if insertMaxPerm p τ v₀ ≠ 0 then
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
                  (insertMaxPerm p τ).meshCount (pat123 (shadingX4 6)) *
                MvPolynomial.X 1 ^ (insertMaxPerm p τ).meshCount (pat132 (shadingX4 6))
             else 0) =
            (if p = v₀ then MvPolynomial.X 0 else if p = u₀ then MvPolynomial.X 1 else 1) * M := by
          intro p
          have hne0 : insertMaxPerm p τ v₀ ≠ 0 := fun h ↦
            hτ0 ((insertMaxPerm_apply_last_eq_zero_iff p τ).mp h).2
          have hocc := meshOccCount_insertMaxPerm_shadingX4_six p τ
          change (insertMaxPerm p τ).meshCount (pat123 (shadingX4 6)) =
              τ.meshCount (pat123 (shadingX4 6)) +
                (if τ (Fin.last (m + 1)) ≠ 0 ∧ p = v₀ then 1 else 0) ∧
            (insertMaxPerm p τ).meshCount (pat132 (shadingX4 6)) =
              τ.meshCount (pat132 (shadingX4 6)) +
                (if τ (Fin.last (m + 1)) ≠ 0 ∧ p = u₀ then 1 else 0) at hocc
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hne0 h, hocc.1, hocc.2]
          by_cases hpv : p = v₀
          · subst hpv
            have hc1 : τ (Fin.last (m + 1)) ≠ 0 ∧ v₀ = v₀ := ⟨hτ0, rfl⟩
            have hc2 : ¬ (τ (Fin.last (m + 1)) ≠ 0 ∧ v₀ = u₀) := fun h ↦ huv₀_ne.symm h.2
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero, pow_add, pow_one]
            dsimp only [M]
            ring
          · by_cases hpu : p = u₀
            · subst hpu
              have hc1 : ¬ (τ (Fin.last (m + 1)) ≠ 0 ∧ u₀ = v₀) := fun h ↦ huv₀_ne h.2
              have hc2 : τ (Fin.last (m + 1)) ≠ 0 ∧ u₀ = u₀ := ⟨hτ0, rfl⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
                ite_eq_left_iff.mpr fun h ↦ absurd hc2 h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hpv,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero, pow_add, pow_one]
              dsimp only [M]
              ring
            · simp only [hpv, hpu, and_false, ↓reduceIte, add_zero, one_mul, M]
        simp_rw [hp_term, ← Finset.sum_mul]
        congr 1
        rw [huniv, Finset.sum_insert hv₀_not, Finset.sum_insert hu₀_not]
        have hrest_sum : ∑ p ∈ (Finset.univ.erase v₀).erase u₀,
            (if p = v₀ then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
             else if p = u₀ then MvPolynomial.X 1 else 1) =
            (m + 1 : MvPolynomial (Fin 2) ℤ) := by
          have hcongr : ∑ p ∈ (Finset.univ.erase v₀).erase u₀,
              (if p = v₀ then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
               else if p = u₀ then MvPolynomial.X 1 else 1) =
              ∑ _p ∈ (Finset.univ.erase v₀).erase u₀, (1 : MvPolynomial (Fin 2) ℤ) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp only [Finset.mem_erase] at hp
            simp [hp.1, hp.2.1]
          rw [hcongr, Finset.sum_const, hcard_rest, nsmul_one]
          push_cast; rfl
        simp only [↓reduceIte, huv₀_ne, hrest_sum]
        ring
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Equiv.Perm (Fin (m + 2)) ↦ τ (Fin.last (m + 1)) = 0)]
    congr 1
    · rw [polyT1_succ]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      simp [(Finset.mem_filter.mp hτ).2]
    · rw [polyT2_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      simp [(Finset.mem_filter.mp hτ).2]
  have hsplit : polyTℤ (m + 2) (shadingX4 6) = polyT1 (m + 2) + polyT2 (m + 2) :=
    polyTℤ_eq_polyT1_add_polyT2 (m + 1)
  have hT2_eq : polyT2 (m + 2) = polyTℤ (m + 2) (shadingX4 6) - polyT1 (m + 2) :=
    eq_sub_of_add_eq' hsplit.symm
  have hT1 : polyT1 (m + 2) = ((m + 1).factorial : MvPolynomial (Fin 2) ℤ) :=
    polyT1_eq_factorial (m + 1)
  rw [hraw, hT2_eq, hT1]
  ring

/-- **Section 5.2, Eq. (8) (`recur-T2-pair 18`)**: for `n ≥ 2`,
`T^{(2)}_n(x, y) = (n + x + y - 2) T_{n - 1}(x, y) + (3 - n - x - y) (n - 2)!`. -/
theorem polyT2_eq_recurrence {n : ℕ} (hn : 2 ≤ n) :
    polyT2 n =
      ((n : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
          polyTℤ (n - 1) (shadingX4 6) +
        (3 - (n : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X 0 - MvPolynomial.X 1) *
          ((n - 2).factorial : MvPolynomial (Fin 2) ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases d with
  | zero =>
    have hT1 : polyTℤ 1 (shadingX4 6) = 1 := by rw [polyTℤ_def, polyT_one, map_one]
    rw [polyT2_two]
    change (1 : MvPolynomial (Fin 2) ℤ) =
      (((2 : ℕ) : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
        polyTℤ 1 (shadingX4 6) +
      (3 - ((2 : ℕ) : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X 0 - MvPolynomial.X 1) *
        ((0 : ℕ).factorial : MvPolynomial (Fin 2) ℤ)
    rw [hT1, Nat.factorial_zero]
    push_cast
    ring
  | succ m =>
    change polyT2 (m + 3) =
      (((m + 3 : ℕ) : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
        polyTℤ (m + 2) (shadingX4 6) +
      (3 - ((m + 3 : ℕ) : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X 0 - MvPolynomial.X 1) *
        ((m + 1).factorial : MvPolynomial (Fin 2) ℤ)
    rw [polyT2_succ_succ_succ m]
    push_cast
    ring

/-- **Section 5.2, Eq. (9) (`genera-box-4`)**: for `n ≥ 2`,
`T_n(x, y) = (n + x + y - 2) T_{n - 1}(x, y) + (2 - x - y) (n - 2)!` on `X^(4)_6`. -/
theorem polyTℤ_shadingX4_six_recurrence {n : ℕ} (hn : 2 ≤ n) :
    polyTℤ n (shadingX4 6) =
      ((n : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
          polyTℤ (n - 1) (shadingX4 6) +
        (2 - MvPolynomial.X 0 - MvPolynomial.X 1) *
          ((n - 2).factorial : MvPolynomial (Fin 2) ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h5 := polyTℤ_eq_polyT1_add_polyT2 (m + 1)
  have h6 := polyT1_eq_factorial (m + 1)
  have h7 := polyT2_eq_recurrence (n := m + 2) (by omega)
  have hsub1 : m + 2 - 1 = m + 1 := rfl
  have hsub2 : m + 2 - 2 = m := rfl
  rw [hsub1, hsub2] at h7 ⊢
  rw [Nat.factorial_succ] at h6
  change polyTℤ (m + 2) (shadingX4 6) = _
  rw [h5, h6, h7]
  push_cast
  ring

theorem polyTℤ_succ_succ_succ_shadingX4_six (m : ℕ) :
    polyTℤ (m + 3) (shadingX4 6) =
      ((m + 1 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1) *
          polyTℤ (m + 2) (shadingX4 6) +
        (2 - MvPolynomial.X 0 - MvPolynomial.X 1) *
          ((m + 1).factorial : MvPolynomial (Fin 2) ℤ) := by
  have h := polyTℤ_shadingX4_six_recurrence (n := m + 3) (by omega)
  change polyTℤ (m + 3) (shadingX4 6) =
    (((m + 3 : ℕ) : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
      polyTℤ (m + 2) (shadingX4 6) +
    (2 - MvPolynomial.X 0 - MvPolynomial.X 1) *
      ((m + 1).factorial : MvPolynomial (Fin 2) ℤ) at h
  rw [h]
  push_cast
  ring

/-! ### Matching recurrence for `shadingX1 9` and Theorem 5.6 (`Pairs X^(4)_6 and Y^(4)_6`) -/

private lemma choose_succ_mul_sub_factorial {m i : ℕ} (hi : i ≤ m) :
    (m + 1).choose i * (m + 1 - i).factorial =
      (m + 1) * (m.choose i * (m - i).factorial) := by
  apply Nat.mul_right_cancel (Nat.factorial_pos i)
  have h1 : (m + 1).choose i * (m + 1 - i).factorial * i.factorial = (m + 1).factorial := by
    calc
      (m + 1).choose i * (m + 1 - i).factorial * i.factorial =
          (m + 1).choose i * i.factorial * (m + 1 - i).factorial := by ring
      _ = (m + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (m + 1) * (m.choose i * (m - i).factorial) * i.factorial = (m + 1).factorial := by
    calc
      (m + 1) * (m.choose i * (m - i).factorial) * i.factorial =
          (m + 1) * (m.choose i * i.factorial * (m - i).factorial) := by ring
      _ = (m + 1) * m.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hi]
      _ = (m + 1).factorial := (Nat.factorial_succ m).symm
  exact h1.trans h2.symm

private lemma polyT_succ_succ_liftShading_baseX1 (m : ℕ) (S : Finset (ℕ × ℕ)) :
    polyT (m + 2) (liftShading baseX1 S) =
      MvPolynomial.C (m + 1) * polyT (m + 1) (liftShading baseX1 S) + polyH (m + 1) S := by
  change polyT ((m + 1) + 1) (liftShading baseX1 S) = _
  rw [polyT_liftShading_baseX1 (m + 1) S, Finset.sum_range_succ, polyT_liftShading_baseX1 m S,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← mul_assoc, ← map_mul, choose_succ_mul_sub_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  · simp

private lemma polyTℤ_shadingX1_nine_recurrence {n : ℕ} (hn : 2 ≤ n) :
    polyTℤ n (shadingX1 9) =
      ((n : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
          polyTℤ (n - 1) (shadingX1 9) +
        (2 - MvPolynomial.X 0 - MvPolynomial.X 1) *
          ((n - 2).factorial : MvPolynomial (Fin 2) ℤ) := by
  let Hℤ : ℕ → MvPolynomial (Fin 2) ℤ := fun k ↦
    MvPolynomial.map Int.ofNatHom (polyH k (innerX1 9))
  have hstepT : ∀ k : ℕ, polyTℤ (k + 2) (shadingX1 9) =
      ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℤ) * polyTℤ (k + 1) (shadingX1 9) + Hℤ (k + 1) := by
    intro k
    rw [polyTℤ_def, polyTℤ_def]
    change MvPolynomial.map Int.ofNatHom (polyT (k + 2) (liftShading baseX1 (innerX1 9))) =
      ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℤ) *
        MvPolynomial.map Int.ofNatHom (polyT (k + 1) (liftShading baseX1 (innerX1 9))) + Hℤ (k + 1)
    rw [polyT_succ_succ_liftShading_baseX1, map_add, map_mul, MvPolynomial.map_C]
    rfl
  have hstepH : ∀ k : ℕ, Hℤ (k + 2) =
      ((k : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1) * Hℤ (k + 1) := by
    intro k
    dsimp only [Hℤ]
    rw [polyH_succ_succ_innerX1_nine k, map_mul, map_add, map_add, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.map_X]
    rfl
  have hrel : ∀ k : ℕ, Hℤ (k + 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * polyTℤ (k + 1) (shadingX1 9) +
        (2 - MvPolynomial.X 0 - MvPolynomial.X 1) * (k.factorial : MvPolynomial (Fin 2) ℤ) := by
    intro k
    induction k with
    | zero =>
      have hH1 : Hℤ 1 = 1 := by
        dsimp only [Hℤ]
        have h1 := polyH_innerX1_lemma_2_5 (S := innerX1 9) (by simp) (n := 1) le_rfl
        have h1' : polyH 1 (innerX1 9) = 1 := by simpa using h1
        rw [h1', map_one]
      have hT1 : polyTℤ 1 (shadingX1 9) = 1 := by rw [polyTℤ_def, polyT_one, map_one]
      rw [hH1, hT1, Nat.factorial_zero]
      push_cast
      ring
    | succ k ih =>
      rw [hstepH k, hstepT k, ih, Nat.factorial_succ]
      push_cast
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub1 : m + 2 - 1 = m + 1 := rfl
  have hsub2 : m + 2 - 2 = m := rfl
  rw [hsub1, hsub2]
  change polyTℤ (m + 2) (shadingX1 9) = _
  rw [hstepT m, hrel m]
  push_cast
  ring

private lemma polyT_shadingX4_six_eq_shadingX1_nine (n : ℕ) :
    polyT n (shadingX4 6) = polyT n (shadingX1 9) := by
  apply MvPolynomial.map_injective Int.ofNatHom Nat.cast_injective
  rw [← polyTℤ_def, ← polyTℤ_def]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [polyTℤ_def, polyTℤ_def, polyT_zero, polyT_zero]
    | 1 => rw [polyTℤ_def, polyTℤ_def, polyT_one, polyT_one]
    | m + 2 =>
      rw [polyTℤ_shadingX4_six_recurrence (by omega),
        polyTℤ_shadingX1_nine_recurrence (by omega)]
      have hsub : m + 2 - 1 = m + 1 := rfl
      rw [hsub, ih (m + 1) (by omega)]

/-- Shading `X^(4)_6` shares the same joint distribution on `S_n` as `X^(1)_9`. -/
theorem sameJointDistribution_shadingX4_six_shadingX1_nine :
    SameJointDistribution123And132 (shadingX4 6) (shadingX1 9) := by
  rw [← sameJointDistribution_pat123_pat132_iff, sameJointDist_iff_jointDistPoly_eq]
  intro n
  rw [← polyT_def, ← polyT_def]
  exact polyT_shadingX4_six_eq_shadingX1_nine n

/-- Shading `Y^(4)_6` shares the same joint distribution on `S_n` as `X^(1)_9`. -/
theorem sameJointDistribution_shadingY4_six_shadingX1_nine :
    SameJointDistribution123And132 (shadingY4 6) (shadingX1 9) := by
  have hYX : SameJointDistribution123And132 (shadingY4 6) (shadingX4 6) := by
    rw [← transposeShading_shadingX4]
    exact sameJointDistribution123And132_symm sameJointDistribution123And132_transposeShading
  exact sameJointDistribution123And132_trans hYX
    sameJointDistribution_shadingX4_six_shadingX1_nine

/-- Both `X^(4)_6` and `Y^(4)_6` share the same joint distribution with every pair in
`{X^(1)_9..18, Y^(1)_9..18}`. -/
theorem sameJointDistribution_shadingX4_six_nine_to_eighteen {R : Finset (ℕ × ℕ)}
    (hR : R ∈ shadingsX1Y1NineToEighteen) :
    SameJointDistribution123And132 (shadingX4 6) R ∧
      SameJointDistribution123And132 (shadingY4 6) R := by
  have h9R : SameJointDistribution123And132 (shadingX1 9) R :=
    sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hR)
  exact ⟨sameJointDistribution123And132_trans
      sameJointDistribution_shadingX4_six_shadingX1_nine h9R,
    sameJointDistribution123And132_trans
      sameJointDistribution_shadingY4_six_shadingX1_nine h9R⟩

/-- The mesh patterns `(123, shadingX4 6)` and `(132, shadingX4 6)` are jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingX4_six :
    IsJointlyEquidistributed123And132 (shadingX4 6) := by
  have hsame := (sameJointDist_def _ _ _ _).mp <|
    (sameJointDistribution123And132_iff _ _).mp
      sameJointDistribution_shadingX4_six_shadingX1_nine
  have h9 : IsJointlyEquidistributed123And132 (shadingX1 9) :=
    isJointlyEquidistributed_shadingX1_one_to_twentytwo (by decide) (by decide)
  rw [isJointlyEquidistributed123And132_iff, isJointEquidistributed_def] at h9 ⊢
  intro n k ℓ
  rw [hsame n k ℓ, h9 n k ℓ, ← hsame n ℓ k]

/-- The mesh patterns `(123, shadingY4 6)` and `(132, shadingY4 6)` are jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingY4_six :
    IsJointlyEquidistributed123And132 (shadingY4 6) := by
  rw [← transposeShading_shadingX4, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX4_six

end Papers.arxiv_2506_23148
