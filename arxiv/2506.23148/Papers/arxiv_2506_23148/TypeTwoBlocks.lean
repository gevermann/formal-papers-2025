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

public import Papers.arxiv_2506_23148.UniqueSwap
import Mathlib.Data.Finset.Sort

/-!
# LTR-Minima Block Localization and Fiber Reductions for Type `X^(2)` / `Y^(2)`

Develops the left-to-right minima block decomposition `blockA π m` of Section 3 (`arXiv:2506.23148`,
Figure 2) uniformly for any border shading `B` with `baseX2NoCorner ⊆ B ⊆ baseX2`, establishing
occurrence localization, block-fiber invariance, hybrid telescoping on `S_n`, and standardization
onto `Equiv.Perm (Fin (blockA π m).card)` with outer admissibility predicates.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-- Block `A_m(π)` of positions strictly to the right of `m` whose values lie strictly above `π m`
and strictly below every entry to the left of `m`. -/
def blockA {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ m < j ∧ π m < π j ∧ ∀ t < m, π j < π t)

@[simp] theorem mem_blockA {n : ℕ} {π : Equiv.Perm (Fin n)} {m j : Fin n} :
    j ∈ blockA π m ↔ m < j ∧ π m < π j ∧ ∀ t < m, π j < π t := by simp [blockA]

theorem not_isLtrMinAt_of_mem_blockA {n : ℕ} {π : Equiv.Perm (Fin n)} {m j : Fin n}
    (hj : j ∈ blockA π m) : ¬ π.IsLeftToRightMinAt j :=
  fun hmin ↦ absurd (hmin m (mem_blockA.mp hj).1) (not_lt_of_gt (mem_blockA.mp hj).2.1)

theorem disjoint_blockA_of_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {m₁ m₂ : Fin n}
    (hne : m₁ ≠ m₂) : Disjoint (blockA π m₁) (blockA π m₂) := by
  rw [Finset.disjoint_left]; intro j hj1 hj2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd ((mem_blockA.mp hj2).2.2 m₁ hlt) (not_lt_of_gt (mem_blockA.mp hj1).2.1)
  · exact absurd ((mem_blockA.mp hj1).2.2 m₂ hgt) (not_lt_of_gt (mem_blockA.mp hj2).2.1)

private lemma boxCoord_triple_of_gt {n : ℕ} {i u v t : Fin n} (π : Equiv.Perm (Fin n))
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v)) (hit : i < t) :
    boxCoord {i, u, v} π t =
      ((boxCoord {u, v} π t).1 + 1, if π t ≤ π i then 0 else (boxCoord {u, v} π t).2 + 1) := by
  rw [boxCoord_triple π hiu huv hπ, boxCoord_pair π huv]
  simp only [not_le_of_gt hit, ↓reduceIte, Prod.mk.injEq]; constructor <;> split_ifs <;> omega

private lemma noIntruder_liftShading_iff {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v)) :
    (∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ liftShading B S) ↔
      π.IsLeftToRightMinAt i ∧ u ∈ blockA π i ∧ v ∈ blockA π i ∧
        (∀ t ∈ blockA π i, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S) ∧
        ((3, 0) ∈ B → ∀ t : Fin n, i < t → π t < π i → t < v) ∧
        (∀ t : Fin n, i < t → (∃ s < i, π s ≤ π t) →
          (#{w ∈ ({u, v} : Finset (Fin n)) | w < t}, 2) ∉ S) := by
  have hπiu : π i < π u := lt_of_lt_of_le hπ (min_le_left _ _)
  have hπiv : π i < π v := lt_of_lt_of_le hπ (min_le_right _ _)
  have hiv : i < v := hiu.trans huv
  have hnotB : ∀ x y, 1 ≤ x → 1 ≤ y → (x, y) ∉ B := fun x y hx hy hmem ↦ by
    have h2 := hB1 hmem
    simp only [baseX2_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2; omega
  constructor
  · intro hno
    have hleft : ∀ t < i, max (π u) (π v) < π t := fun t hti ↦ by
      by_contra hle; have hle' : π t ≤ max (π u) (π v) := not_lt.mp hle
      apply hno t (ne_of_lt hti) (ne_of_lt (hti.trans hiu)) (ne_of_lt (hti.trans hiv))
      rw [boxCoord_triple π hiu huv hπ]; simp only [hti.le, hle', ↓reduceIte, mem_liftShading]
      left; apply hB0; split_ifs <;> decide
    have huA : u ∈ blockA π i :=
      mem_blockA.mpr ⟨hiu, hπiu, fun t hti ↦ (le_max_left _ _).trans_lt (hleft t hti)⟩
    have hvA : v ∈ blockA π i :=
      mem_blockA.mpr ⟨hiv, hπiv, fun t hti ↦ (le_max_right _ _).trans_lt (hleft t hti)⟩
    refine ⟨fun t hti ↦ hπiu.trans ((le_max_left _ _).trans_lt (hleft t hti)),
      huA, hvA, fun t htA htu htv hmemS ↦ ?_, fun h30 t hit hπti ↦ ?_, ?_⟩
    · rcases mem_blockA.mp htA with ⟨hit, hπit, _⟩
      apply hno t (ne_of_gt hit) htu htv; rw [boxCoord_triple_of_gt π hiu huv hπ hit]
      simp only [not_le_of_gt hπit, ↓reduceIte, mem_liftShading]
      exact Or.inr ⟨by omega, by omega, by simpa using hmemS⟩
    · by_contra hvt
      have htu : t ≠ u := fun h ↦ absurd (h ▸ hπti) (not_lt_of_gt hπiu)
      have htv : t ≠ v := fun h ↦ absurd (h ▸ hπti) (not_lt_of_gt hπiv)
      have hvt' : v < t := lt_of_le_of_ne (not_lt.mp hvt) htv.symm
      apply hno t (ne_of_gt hit) htu htv
      rw [boxCoord_triple_of_gt π hiu huv hπ hit, boxCoord_pair π huv]
      simp [hπti.le, not_le_of_gt (huv.trans hvt'), not_le_of_gt hvt', h30]
    · rintro t hit ⟨s, hsi, hπst⟩ hmemS
      have htu : t ≠ u := fun h ↦ absurd (h ▸ (mem_blockA.mp huA).2.2 s hsi) (not_lt_of_ge hπst)
      have htv : t ≠ v := fun h ↦ absurd (h ▸ (mem_blockA.mp hvA).2.2 s hsi) (not_lt_of_ge hπst)
      have hmax : max (π u) (π v) < π t :=
        (max_lt ((mem_blockA.mp huA).2.2 s hsi) ((mem_blockA.mp hvA).2.2 s hsi)).trans_le hπst
      apply hno t (ne_of_gt hit) htu htv; rw [boxCoord_triple_of_gt π hiu huv hπ hit]
      simp only [not_le_of_gt (hπ.trans (min_le_max.trans_lt hmax)), ↓reduceIte, mem_liftShading]
      have h2 : (boxCoord {u, v} π t).2 = 2 := by
        rw [boxCoord_pair π huv]; simp [not_le_of_gt (min_le_max.trans_lt hmax), not_le_of_gt hmax]
      refine Or.inr ⟨by omega, by omega, ?_⟩; simp only [Nat.add_sub_cancel, h2]; rwa [boxCoord_def]
  · rintro ⟨_, huA, hvA, hA, hB30, hC⟩ t hti htu htv hmemR
    rcases lt_or_gt_of_ne hti with hlt | hgt
    · have hmax : max (π u) (π v) < π t :=
        max_lt ((mem_blockA.mp huA).2.2 t hlt) ((mem_blockA.mp hvA).2.2 t hlt)
      rw [boxCoord_triple π hiu huv hπ] at hmemR
      simp only [hlt.le, not_le_of_gt (hπ.trans (min_le_max.trans_lt hmax)),
        not_le_of_gt (min_le_max.trans_lt hmax), not_le_of_gt hmax, ↓reduceIte,
        mem_liftShading] at hmemR
      rcases hmemR with hB | ⟨hx, _, _⟩; · have h2 := hB1 hB; simp [baseX2_def] at h2
      · omega
    · rcases lt_or_gt_of_ne (fun h : π t = π i ↦ hti (π.injective h)) with hπti | hπit
      · rw [boxCoord_triple_of_gt π hiu huv hπ hgt] at hmemR
        simp only [hπti.le, ↓reduceIte, mem_liftShading] at hmemR
        rcases hmemR with hB | ⟨_, hy, _⟩
        · have h2 := hB1 hB
          simp only [baseX2_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
          have hx2 : (boxCoord {u, v} π t).1 = 2 := by omega
          rw [boxCoord_pair π huv] at hx2
          exact absurd (hB30 (by convert hB; omega) t hgt hπti)
            (not_lt_of_gt (by split_ifs at hx2 <;> omega))
        · omega
      · rw [boxCoord_triple_of_gt π hiu huv hπ hgt] at hmemR
        simp only [not_le_of_gt hπit, ↓reduceIte, mem_liftShading] at hmemR
        rcases hmemR with hB | ⟨_, _, hS'⟩
        · exact hnotB _ _ (by omega) (by omega) hB
        · simp only [Nat.add_sub_cancel] at hS'
          by_cases hall : ∀ s < i, π t < π s
          · exact hA t (mem_blockA.mpr ⟨hgt, hπit, hall⟩) htu htv hS'
          · push Not at hall; rcases hall with ⟨s, hsi, hπst⟩
            have hmax : max (π u) (π v) < π t :=
              (max_lt ((mem_blockA.mp huA).2.2 s hsi) ((mem_blockA.mp hvA).2.2 s hsi)).trans_le hπst
            have h2 : (boxCoord {u, v} π t).2 = 2 := by
              rw [boxCoord_pair π huv]
              simp [not_le_of_gt (min_le_max.trans_lt hmax), not_le_of_gt hmax]
            rw [← Prod.eta (boxCoord {u, v} π t), h2, boxCoord_def] at hS'
            exact hC t hgt ⟨s, hsi, hπst⟩ hS'

/-- Block localization of `IsOcc123 (liftShading B S)` when `baseX2NoCorner ⊆ B ⊆ baseX2`. -/
theorem isOcc123_liftShading_iff {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc123 (liftShading B S) π i u v ↔
      π.IsLeftToRightMinAt i ∧ u ∈ blockA π i ∧ v ∈ blockA π i ∧ u < v ∧ π u < π v ∧
        (∀ t ∈ blockA π i, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S) ∧
        ((3, 0) ∈ B → ∀ t : Fin n, i < t → π t < π i → t < v) ∧
        (∀ t : Fin n, i < t → (∃ s < i, π s ≤ π t) →
          (#{w ∈ ({u, v} : Finset (Fin n)) | w < t}, 2) ∉ S) := by
  rw [isOcc123_def]
  refine ⟨fun ⟨hiu, huv, hπiu, hπuv, hno⟩ ↦ ?_,
    fun ⟨hmin, huA, hvA, huv, hπuv, hA, hB30, hC⟩ ↦ ?_⟩
  · rcases (noIntruder_liftShading_iff hB0 hB1 hiu huv (lt_min hπiu (hπiu.trans hπuv))).mp hno with
      ⟨hmin, huA, hvA, hA, hB30, hC⟩
    exact ⟨hmin, huA, hvA, huv, hπuv, hA, hB30, hC⟩
  · exact ⟨(mem_blockA.mp huA).1, huv, (mem_blockA.mp huA).2.1, hπuv, (noIntruder_liftShading_iff
      hB0 hB1 (mem_blockA.mp huA).1 huv (lt_min (mem_blockA.mp huA).2.1
        ((mem_blockA.mp huA).2.1.trans hπuv))).mpr ⟨hmin, huA, hvA, hA, hB30, hC⟩⟩

/-- Block localization of `IsOcc132 (liftShading B S)` when `baseX2NoCorner ⊆ B ⊆ baseX2`. -/
theorem isOcc132_liftShading_iff {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc132 (liftShading B S) π i u v ↔
      π.IsLeftToRightMinAt i ∧ u ∈ blockA π i ∧ v ∈ blockA π i ∧ u < v ∧ π v < π u ∧
        (∀ t ∈ blockA π i, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S) ∧
        ((3, 0) ∈ B → ∀ t : Fin n, i < t → π t < π i → t < v) ∧
        (∀ t : Fin n, i < t → (∃ s < i, π s ≤ π t) →
          (#{w ∈ ({u, v} : Finset (Fin n)) | w < t}, 2) ∉ S) := by
  rw [isOcc132_def]
  refine ⟨fun ⟨hiu, huv, hπiv, hπvu, hno⟩ ↦ ?_,
    fun ⟨hmin, huA, hvA, huv, hπvu, hA, hB30, hC⟩ ↦ ?_⟩
  · rcases (noIntruder_liftShading_iff hB0 hB1 hiu huv (lt_min (hπiv.trans hπvu) hπiv)).mp hno with
      ⟨hmin, huA, hvA, hA, hB30, hC⟩
    exact ⟨hmin, huA, hvA, huv, hπvu, hA, hB30, hC⟩
  · exact ⟨(mem_blockA.mp huA).1, huv, (mem_blockA.mp hvA).2.1, hπvu, (noIntruder_liftShading_iff
      hB0 hB1 (mem_blockA.mp huA).1 huv (lt_min ((mem_blockA.mp hvA).2.1.trans hπvu)
        (mem_blockA.mp hvA).2.1)).mpr ⟨hmin, huA, hvA, hA, hB30, hC⟩⟩

/-! ### Per-block occurrence counts, fibers, and hybrid telescoping -/

/-- Number of `(123, R)` occurrences in `π` starting at position `m`. -/
def occ123At {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (m : Fin n) : ℕ :=
  #{p : Fin n × Fin n | IsOcc123 R π m p.1 p.2}

/-- Number of `(132, R)` occurrences in `π` starting at position `m`. -/
def occ132At {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (m : Fin n) : ℕ :=
  #{p : Fin n × Fin n | IsOcc132 R π m p.1 p.2}

private lemma sum_card_triple_prod {n : ℕ} (P : Fin n → Fin n → Fin n → Prop)
    [∀ a b c, Decidable (P a b c)] :
    (∑ m : Fin n, #{p : Fin n × Fin n | P m p.1 p.2}) =
      #{p : Fin n × Fin n × Fin n | P p.1 p.2.1 p.2.2} := by
  simp only [Finset.card_filter]; rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (x.1, x.2.1, x.2.2)) (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    (fun ⟨a, b, c⟩ _ ↦ ⟨(a, (b, c)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

theorem sum_occ123At {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    ∑ m : Fin n, occ123At R π m = π.meshCount (pat123 R) := by
  rw [meshOccCount_pat123_eq_card, show occ123Finset R π =
    Finset.univ.filter (fun p ↦ IsOcc123 R π p.1 p.2.1 p.2.2) by ext p; simp]
  exact sum_card_triple_prod (IsOcc123 R π)

theorem sum_occ132At {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    ∑ m : Fin n, occ132At R π m = π.meshCount (pat132 R) := by
  rw [meshOccCount_pat132_eq_card, show occ132Finset R π =
    Finset.univ.filter (fun p ↦ IsOcc132 R π p.1 p.2.1 p.2.2) by ext p; simp]
  exact sum_card_triple_prod (IsOcc132 R π)

theorem occ123At_eq_zero_of_not_ltrMin {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    {π : Equiv.Perm (Fin n)} {m : Fin n} (hm : ¬ π.IsLeftToRightMinAt m) :
    occ123At (liftShading B S) π m = 0 := by
  rw [occ123At, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ _ hocc; exact hm ((isOcc123_liftShading_iff hB0 hB1 π m u v).mp hocc).1

theorem occ132At_eq_zero_of_not_ltrMin {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    {π : Equiv.Perm (Fin n)} {m : Fin n} (hm : ¬ π.IsLeftToRightMinAt m) :
    occ132At (liftShading B S) π m = 0 := by
  rw [occ132At, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ _ hocc; exact hm ((isOcc132_liftShading_iff hB0 hB1 π m u v).mp hocc).1

/-- Fiber of permutations agreeing with `π` outside `blockA π m`. -/
def blockFiber {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun τ ↦ ∀ j ∉ blockA π m, τ j = π j)

@[simp] theorem mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m : Fin n} :
    τ ∈ blockFiber π m ↔ ∀ j ∉ blockA π m, τ j = π j := by simp [blockFiber]

theorem image_blockA_eq_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m : Fin n}
    (hτ : τ ∈ blockFiber π m) : (blockA π m).image τ = (blockA π m).image π := by
  rw [mem_blockFiber] at hτ; apply Finset.eq_of_subset_of_card_le
  · intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hjA, rfl⟩
    by_cases hj' : π.symm (τ j) ∈ blockA π m
    · exact Finset.mem_image.mpr ⟨π.symm (τ j), hj', π.apply_symm_apply _⟩
    · have heq : π.symm (τ j) = j := τ.injective ((hτ _ hj').trans (π.apply_symm_apply _))
      exact False.elim (hj' (by rwa [heq]))
  · rw [Finset.card_image_of_injective _ π.injective, Finset.card_image_of_injective _ τ.injective]

theorem blockA_eq_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m : Fin n}
    (hτ : τ ∈ blockFiber π m) : blockA τ m = blockA π m := by
  have himg := image_blockA_eq_of_mem_blockFiber hτ
  have hle : ∀ s ≤ m, τ s = π s := fun s hs ↦
    mem_blockFiber.mp hτ s (fun hA ↦ not_lt_of_ge hs (mem_blockA.mp hA).1)
  ext j; by_cases hjA : j ∈ blockA π m
  · rcases Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem τ hjA) with ⟨w, hwA, hw_eq⟩
    have hj' := mem_blockA.mp hjA; have hw' := mem_blockA.mp hwA
    exact ⟨fun _ ↦ hjA, fun _ ↦ mem_blockA.mpr ⟨hj'.1, by rw [hle m le_rfl, ← hw_eq]; exact hw'.2.1,
      fun t ht ↦ by rw [hle t ht.le, ← hw_eq]; exact hw'.2.2 t ht⟩⟩
  · have hτj : τ j = π j := mem_blockFiber.mp hτ j hjA
    refine ⟨fun hjτ ↦ ?_, fun h ↦ absurd h hjA⟩; rcases mem_blockA.mp hjτ with ⟨hmj, h1, h2⟩
    exact absurd (mem_blockA.mpr ⟨hmj, by rwa [← hle m le_rfl, ← hτj],
      fun t ht ↦ by rw [← hle t ht.le, ← hτj]; exact h2 t ht⟩) hjA

theorem mem_blockFiber_symm {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m : Fin n}
    (hτ : τ ∈ blockFiber π m) : π ∈ blockFiber τ m := by
  rw [mem_blockFiber, blockA_eq_of_mem_blockFiber hτ]
  exact fun j hj ↦ (mem_blockFiber.mp hτ j hj).symm

theorem isLtrMinAt_iff_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m : Fin n}
    (hτ : τ ∈ blockFiber π m) (m' : Fin n) : τ.IsLeftToRightMinAt m' ↔ π.IsLeftToRightMinAt m' := by
  suffices ∀ {ω₁ ω₂ : Equiv.Perm (Fin n)}, ω₂ ∈ blockFiber ω₁ m →
      ω₁.IsLeftToRightMinAt m' → ω₂.IsLeftToRightMinAt m' from
    ⟨this (mem_blockFiber_symm hτ), this hτ⟩
  intro ω₁ ω₂ hω hmin t htm'
  have hωm' := mem_blockFiber.mp hω m' (fun h ↦ not_isLtrMinAt_of_mem_blockA h hmin)
  have hωm := mem_blockFiber.mp hω m (fun h ↦ lt_irrefl m (mem_blockA.mp h).1)
  rw [hωm']; by_cases htA : t ∈ blockA ω₁ m
  · exact (hmin m ((mem_blockA.mp htA).1.trans htm')).trans
      (hωm.symm ▸ (mem_blockA.mp (blockA_eq_of_mem_blockFiber hω ▸ htA)).2.1)
  · rw [mem_blockFiber.mp hω t htA]; exact hmin t htm'

theorem blockA_other_eq_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m m' : Fin n}
    (hτ : τ ∈ blockFiber π m) (hm' : π.IsLeftToRightMinAt m') : blockA τ m' = blockA π m' := by
  by_cases hmeq : m' = m
  · exact hmeq ▸ blockA_eq_of_mem_blockFiber hτ
  · suffices ∀ {ω₁ ω₂ : Equiv.Perm (Fin n)}, ω₂ ∈ blockFiber ω₁ m → ω₁.IsLeftToRightMinAt m' →
        blockA ω₁ m' ⊆ blockA ω₂ m' from
      Finset.Subset.antisymm
        (this (mem_blockFiber_symm hτ) ((isLtrMinAt_iff_of_mem_blockFiber hτ m').mpr hm'))
        (this hτ hm')
    intro ω₁ ω₂ hω hmin j hjA'
    have hωj := mem_blockFiber.mp hω j
      (Finset.disjoint_left.mp (disjoint_blockA_of_ne hmeq) hjA')
    have hωm' := mem_blockFiber.mp hω m' (fun h ↦ not_isLtrMinAt_of_mem_blockA h hmin)
    have hωm := mem_blockFiber.mp hω m (fun h ↦ lt_irrefl m (mem_blockA.mp h).1)
    rcases mem_blockA.mp hjA' with ⟨hm'j, hlt1, hlt2⟩
    refine mem_blockA.mpr ⟨hm'j, hωm'.symm ▸ hωj.symm ▸ hlt1, fun t htm' ↦ ?_⟩
    rw [hωj]; by_cases htA : t ∈ blockA ω₁ m
    · exact (hlt2 m ((mem_blockA.mp htA).1.trans htm')).trans
        (hωm.symm ▸ (mem_blockA.mp (blockA_eq_of_mem_blockFiber hω ▸ htA)).2.1)
    · rw [mem_blockFiber.mp hω t htA]; exact hlt2 t htm'

private lemma below_ltrMin_iff_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)}
    {m m' t : Fin n} (hτ : τ ∈ blockFiber π m) (hm' : π.IsLeftToRightMinAt m') :
    τ t < τ m' ↔ π t < π m' := by
  suffices ∀ {ω₁ ω₂ : Equiv.Perm (Fin n)}, ω₂ ∈ blockFiber ω₁ m → ω₁.IsLeftToRightMinAt m' →
      ω₁ t < ω₁ m' → ω₂ t < ω₂ m' from
    ⟨this (mem_blockFiber_symm hτ) ((isLtrMinAt_iff_of_mem_blockFiber hτ m').mpr hm'), this hτ hm'⟩
  intro ω₁ ω₂ hω hmin hlt
  have hm'_not : m' ∉ blockA ω₁ m := fun h ↦ not_isLtrMinAt_of_mem_blockA h hmin
  rw [mem_blockFiber.mp hω m' hm'_not]; by_cases htA : t ∈ blockA ω₁ m
  · have htA2 : t ∈ blockA ω₂ m := blockA_eq_of_mem_blockFiber hω ▸ htA
    rcases lt_trichotomy m' m with hm'm | rfl | hmm'
    · exact ((mem_blockA.mp htA2).2.2 m' hm'm).trans_eq (mem_blockFiber.mp hω m' hm'_not)
    · exact absurd (mem_blockA.mp htA).2.1 (not_lt_of_gt hlt)
    · exact absurd (hmin m hmm') (not_lt_of_gt (hlt.trans' (mem_blockA.mp htA).2.1))
  · rwa [mem_blockFiber.mp hω t htA]

private lemma caseC_iff_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)}
    {m m' t : Fin n} (hτ : τ ∈ blockFiber π m) (hm' : π.IsLeftToRightMinAt m') :
    (∃ s < m', τ s ≤ τ t) ↔ (∃ s < m', π s ≤ π t) := by
  suffices ∀ {ω₁ ω₂ : Equiv.Perm (Fin n)}, ω₂ ∈ blockFiber ω₁ m → ω₁.IsLeftToRightMinAt m' →
      (∃ s < m', ω₁ s ≤ ω₁ t) → (∃ s < m', ω₂ s ≤ ω₂ t) from
    ⟨this (mem_blockFiber_symm hτ) ((isLtrMinAt_iff_of_mem_blockFiber hτ m').mpr hm'), this hτ hm'⟩
  rintro ω₁ ω₂ hω _ ⟨s, hsm', hst⟩; by_cases htA : t ∈ blockA ω₁ m
  · rcases lt_trichotomy m' m with hm'm | rfl | hmm'
    · exact absurd ((mem_blockA.mp htA).2.2 s (hsm'.trans hm'm)) (not_lt_of_ge hst)
    · exact absurd ((mem_blockA.mp htA).2.2 s hsm') (not_lt_of_ge hst)
    · exact ⟨m, hmm', (mem_blockA.mp (blockA_eq_of_mem_blockFiber hω ▸ htA)).2.1.le⟩
  · rw [mem_blockFiber.mp hω t htA]; by_cases hsA : s ∈ blockA ω₁ m
    · have hωm := mem_blockFiber.mp hω m (fun h ↦ lt_irrefl m (mem_blockA.mp h).1)
      exact ⟨m, (mem_blockA.mp hsA).1.trans hsm', hωm.symm ▸ ((mem_blockA.mp hsA).2.1.le.trans hst)⟩
    · exact ⟨s, hsm', (mem_blockFiber.mp hω s hsA).symm ▸ hst⟩

private lemma blockCond_iff_of_mem_blockFiber {n : ℕ} {B S : Finset (ℕ × ℕ)}
    {π τ : Equiv.Perm (Fin n)} {m m' u v : Fin n}
    (hτ : τ ∈ blockFiber π m) (hm' : π.IsLeftToRightMinAt m') (hne : m' ≠ m)
    (hu : u ∈ blockA π m') (hv : v ∈ blockA π m') :
    ((∀ t ∈ blockA π m', t ≠ u → t ≠ v → boxCoord {u, v} τ t ∉ S) ∧
        ((3, 0) ∈ B → ∀ t : Fin n, m' < t → τ t < τ m' → t < v) ∧
        (∀ t : Fin n, m' < t → (∃ s < m', τ s ≤ τ t) →
          (#{w ∈ ({u, v} : Finset (Fin n)) | w < t}, 2) ∉ S)) ↔
      ((∀ t ∈ blockA π m', t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S) ∧
        ((3, 0) ∈ B → ∀ t : Fin n, m' < t → π t < π m' → t < v) ∧
        (∀ t : Fin n, m' < t → (∃ s < m', π s ≤ π t) →
          (#{w ∈ ({u, v} : Finset (Fin n)) | w < t}, 2) ∉ S)) := by
  have hval : ∀ w ∈ blockA π m', τ w = π w := fun w hw ↦
    mem_blockFiber.mp hτ w (Finset.disjoint_left.mp (disjoint_blockA_of_ne hne) hw)
  have hbox : ∀ t ∈ blockA π m', boxCoord {u, v} τ t = boxCoord {u, v} π t := fun t ht ↦ by
    rw [boxCoord_def, boxCoord_def, hval t ht]
    congr 1
    congr 1
    exact Finset.filter_congr fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · rw [hval s hu]
      · rw [Finset.mem_singleton.mp hs', hval v hv]
  exact and_congr (forall_congr' fun t ↦ imp_congr_right fun ht ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ by rw [hbox t ht])
    (and_congr (imp_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦
        imp_congr_left (below_ltrMin_iff_of_mem_blockFiber hτ hm'))
      (forall_congr' fun t ↦ imp_congr_right fun _ ↦
        imp_congr_left (caseC_iff_of_mem_blockFiber hτ hm')))

theorem occAt_eq_of_mem_blockFiber {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    {π τ : Equiv.Perm (Fin n)} {m m' : Fin n} (hτ : τ ∈ blockFiber π m) (hne : m' ≠ m) :
    occ123At (liftShading B S) τ m' = occ123At (liftShading B S) π m' ∧
      occ132At (liftShading B S) τ m' = occ132At (liftShading B S) π m' := by
  by_cases hm' : π.IsLeftToRightMinAt m'
  · have hτm' : τ.IsLeftToRightMinAt m' := (isLtrMinAt_iff_of_mem_blockFiber hτ m').mpr hm'
    have hAeq : blockA τ m' = blockA π m' := blockA_other_eq_of_mem_blockFiber hτ hm'
    have hval : ∀ w ∈ blockA π m', τ w = π w := fun w hw ↦
      mem_blockFiber.mp hτ w (Finset.disjoint_left.mp (disjoint_blockA_of_ne hne) hw)
    constructor <;> [simp only [occ123At]; simp only [occ132At]] <;> congr 1 <;> ext ⟨u, v⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOcc123_liftShading_iff hB0 hB1,
        isOcc132_liftShading_iff hB0 hB1, hτm', hm', hAeq] <;>
      refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ ?_ <;>
      (rw [hval u hu, hval v hv];
        exact and_congr_right fun _ ↦ blockCond_iff_of_mem_blockFiber hτ hm' hne hu hv)
  · have hτm' : ¬ τ.IsLeftToRightMinAt m' :=
      fun h ↦ hm' ((isLtrMinAt_iff_of_mem_blockFiber hτ m').mp h)
    rw [occ123At_eq_zero_of_not_ltrMin hB0 hB1 hm', occ123At_eq_zero_of_not_ltrMin hB0 hB1 hτm',
      occ132At_eq_zero_of_not_ltrMin hB0 hB1 hm', occ132At_eq_zero_of_not_ltrMin hB0 hB1 hτm']
    exact ⟨rfl, rfl⟩

private def outsideSig {n : ℕ} (m : Fin n) (π : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) :=
  fun j ↦ if j ∈ blockA π m then none else some (π j)

private lemma outsideSig_eq_iff_mem_blockFiber {n : ℕ} {m : Fin n} (π τ : Equiv.Perm (Fin n)) :
    outsideSig m τ = outsideSig m π ↔ τ ∈ blockFiber π m := by
  refine ⟨fun heq ↦ mem_blockFiber.mpr fun j hjA ↦ ?_, fun hτ ↦ ?_⟩
  · have hj := congrFun heq j
    simp only [outsideSig, hjA, ↓reduceIte] at hj; split_ifs at hj; exact Option.some.inj hj
  · ext j; simp only [outsideSig, blockA_eq_of_mem_blockFiber hτ]
    split_ifs with hjA <;> [rfl; rw [mem_blockFiber.mp hτ j hjA]]

private lemma sum_ite_lt_erase {n M : ℕ} (hMn : M < n) (f g : Fin n → ℕ) :
    (∑ m : Fin n, if m.val < M then f m else g m) =
        (∑ m ∈ Finset.univ.erase ⟨M, hMn⟩, if m.val < M then f m else g m) + g ⟨M, hMn⟩ ∧
      (∑ m : Fin n, if m.val < M + 1 then f m else g m) =
        (∑ m ∈ Finset.univ.erase ⟨M, hMn⟩, if m.val < M then f m else g m) + f ⟨M, hMn⟩ := by
  constructor
  · have h := (Finset.add_sum_erase Finset.univ
      (fun m : Fin n ↦ if m.val < M then f m else g m) (Finset.mem_univ ⟨M, hMn⟩)).symm
    simp only [lt_irrefl, ↓reduceIte] at h; omega
  · have h := (Finset.add_sum_erase Finset.univ
      (fun m : Fin n ↦ if m.val < M + 1 then f m else g m) (Finset.mem_univ ⟨M, hMn⟩)).symm
    simp only [lt_add_one, ↓reduceIte] at h
    rw [h, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne : m.val ≠ M := fun heq ↦ (Finset.mem_erase.mp hm).1 (Fin.ext heq)
    simp only [show m.val < M + 1 ↔ m.val < M by omega]

/-- Hybrid-count telescoping: per-block joint symmetry of `(occ123At, occ132At)` on `blockFiber π m`
for every LTR minimum `m` implies global `IsJointlyEquidistributed123And132 (liftShading B S)`. -/
theorem isJointlyEquidistributed123And132_of_blockFiber {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    (hfiber : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (m : Fin n), π.IsLeftToRightMinAt m →
      ∀ a b : ℕ,
        #{τ ∈ blockFiber π m |
            occ123At (liftShading B S) τ m = a ∧ occ132At (liftShading B S) τ m = b} =
          #{τ ∈ blockFiber π m |
            occ123At (liftShading B S) τ m = b ∧ occ132At (liftShading B S) τ m = a}) :
    IsJointlyEquidistributed123And132 (liftShading B S) := by
  let R := liftShading B S
  rw [← isJointlyEquidistributed_pat123_pat132_iff, isJointEquidistributed_def]; intro n k ℓ
  let hyb1 (M : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
    ∑ m : Fin n, if m.val < M then occ132At R π m else occ123At R π m
  let hyb2 (M : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
    ∑ m : Fin n, if m.val < M then occ123At R π m else occ132At R π m
  have hstep : ∀ M : ℕ, M ≤ n → #{π : Equiv.Perm (Fin n) | hyb1 M π = k ∧ hyb2 M π = ℓ} =
      #{π : Equiv.Perm (Fin n) | hyb1 0 π = k ∧ hyb2 0 π = ℓ} := by
    intro M hMn; induction M with
    | zero => rfl
    | succ M ih =>
      rw [← ih (Nat.le_of_succ_le hMn)]
      let P1 (π : Equiv.Perm (Fin n)) : Prop := hyb1 (M + 1) π = k ∧ hyb2 (M + 1) π = ℓ
      let P0 (π : Equiv.Perm (Fin n)) : Prop := hyb1 M π = k ∧ hyb2 M π = ℓ
      change #(Finset.univ.filter P1) = #(Finset.univ.filter P0)
      rw [(Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P1)
          (fun π ↦ π.IsLeftToRightMinAt ⟨M, hMn⟩)).symm,
        (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P0)
          (fun π ↦ π.IsLeftToRightMinAt ⟨M, hMn⟩)).symm]
      congr 1
      · let L := Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.IsLeftToRightMinAt ⟨M, hMn⟩)
        rw [show (Finset.univ.filter P1).filter
            (fun π ↦ π.IsLeftToRightMinAt ⟨M, hMn⟩) = L.filter P1
            by ext π; simp [L, and_comm],
          show (Finset.univ.filter P0).filter
            (fun π ↦ π.IsLeftToRightMinAt ⟨M, hMn⟩) = L.filter P0
            by ext π; simp [L, and_comm],
          Finset.card_eq_sum_card_fiberwise (f := outsideSig ⟨M, hMn⟩)
            (t := L.image (outsideSig ⟨M, hMn⟩))
            (fun π hπ ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hπ).1),
          Finset.card_eq_sum_card_fiberwise (f := outsideSig ⟨M, hMn⟩)
            (t := L.image (outsideSig ⟨M, hMn⟩))
            (fun π hπ ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hπ).1)]
        refine Finset.sum_congr rfl fun sig hsig ↦ ?_
        rcases Finset.mem_image.mp hsig with ⟨π₀, hπ₀L, rfl⟩
        have hm₀ : π₀.IsLeftToRightMinAt ⟨M, hMn⟩ := (Finset.mem_filter.mp hπ₀L).2
        let rem (f g : Equiv.Perm (Fin n) → Fin n → ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
          ∑ m ∈ Finset.univ.erase ⟨M, hMn⟩, if m.val < M then f τ m else g τ m
        have hrem : ∀ τ ∈ blockFiber π₀ ⟨M, hMn⟩,
            rem (occ132At R) (occ123At R) τ = rem (occ132At R) (occ123At R) π₀ ∧
              rem (occ123At R) (occ132At R) τ = rem (occ123At R) (occ132At R) π₀ := fun τ hτ ↦ by
          constructor <;> refine Finset.sum_congr rfl fun m hm ↦ ?_ <;>
            have hocc := occAt_eq_of_mem_blockFiber (S := S) hB0 hB1 hτ (Finset.mem_erase.mp hm).1
          · split_ifs <;> [exact hocc.2; exact hocc.1]
          · split_ifs <;> [exact hocc.1; exact hocc.2]
        let C₁ := rem (occ132At R) (occ123At R) π₀; let C₂ := rem (occ123At R) (occ132At R) π₀
        have hfib_eq : ∀ (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
            (c₁ c₂ : Equiv.Perm (Fin n) → ℕ),
            (∀ τ ∈ blockFiber π₀ ⟨M, hMn⟩, Q τ ↔ C₁ + c₁ τ = k ∧ C₂ + c₂ τ = ℓ) →
            #((L.filter Q).filter (fun τ ↦ outsideSig ⟨M, hMn⟩ τ = outsideSig ⟨M, hMn⟩ π₀)) =
              if C₁ ≤ k ∧ C₂ ≤ ℓ then
                #{τ ∈ blockFiber π₀ ⟨M, hMn⟩ | c₁ τ = k - C₁ ∧ c₂ τ = ℓ - C₂}
              else 0 := fun Q _ c₁ c₂ hQ ↦ by
          split_ifs with hbound
          · congr 1; ext τ; simp only [Finset.mem_filter, L, Finset.mem_univ, true_and,
              outsideSig_eq_iff_mem_blockFiber]
            refine ⟨fun ⟨⟨_, hq⟩, hτ⟩ ↦ ?_, fun ⟨hτ, _, _⟩ ↦
              ⟨⟨(isLtrMinAt_iff_of_mem_blockFiber hτ _).mpr hm₀,
                (hQ τ hτ).mpr ⟨by omega, by omega⟩⟩, hτ⟩⟩
            have := (hQ τ hτ).mp hq; exact ⟨hτ, by omega, by omega⟩
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro τ hτ hsig_eq
            have := (hQ τ ((outsideSig_eq_iff_mem_blockFiber π₀ τ).mp hsig_eq)).mp
              (Finset.mem_filter.mp hτ).2
            exact hbound ⟨by omega, by omega⟩
        rw [hfib_eq P1 (fun τ ↦ occ132At R τ ⟨M, hMn⟩) (fun τ ↦ occ123At R τ ⟨M, hMn⟩)
            (fun τ hτ ↦ by
              have hr1 : rem (occ132At R) (occ123At R) τ = C₁ := (hrem τ hτ).1
              have hr2 : rem (occ123At R) (occ132At R) τ = C₂ := (hrem τ hτ).2
              dsimp only [rem] at hr1 hr2
              dsimp only [P1, hyb1, hyb2]
              rw [(sum_ite_lt_erase hMn (occ132At R τ) (occ123At R τ)).2,
                (sum_ite_lt_erase hMn (occ123At R τ) (occ132At R τ)).2, hr1, hr2]),
          hfib_eq P0 (fun τ ↦ occ123At R τ ⟨M, hMn⟩) (fun τ ↦ occ132At R τ ⟨M, hMn⟩)
            (fun τ hτ ↦ by
              have hr1 : rem (occ132At R) (occ123At R) τ = C₁ := (hrem τ hτ).1
              have hr2 : rem (occ123At R) (occ132At R) τ = C₂ := (hrem τ hτ).2
              dsimp only [rem] at hr1 hr2
              dsimp only [P0, hyb1, hyb2]
              rw [(sum_ite_lt_erase hMn (occ132At R τ) (occ123At R τ)).1,
                (sum_ite_lt_erase hMn (occ123At R τ) (occ132At R τ)).1, hr1, hr2])]
        split_ifs
        · simp only [and_comm (a := occ132At R _ ⟨M, hMn⟩ = k - C₁)]
          exact (hfiber n π₀ ⟨M, hMn⟩ hm₀ (k - C₁) (ℓ - C₂)).symm
        · rfl
      · congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun hnot ↦ ?_; dsimp only [P1, P0, hyb1, hyb2]
        rw [(sum_ite_lt_erase hMn (occ132At R τ) (occ123At R τ)).2,
          (sum_ite_lt_erase hMn (occ123At R τ) (occ132At R τ)).2,
          (sum_ite_lt_erase hMn (occ132At R τ) (occ123At R τ)).1,
          (sum_ite_lt_erase hMn (occ123At R τ) (occ132At R τ)).1,
          occ123At_eq_zero_of_not_ltrMin hB0 hB1 hnot, occ132At_eq_zero_of_not_ltrMin hB0 hB1 hnot]
  have hend := hstep n le_rfl
  simp only [hyb1, hyb2, Fin.is_lt, Nat.not_lt_zero, ↓reduceIte, sum_occ123At, sum_occ132At,
    and_comm] at hend
  rw [jointMeshCount_def, jointMeshCount_def]; exact hend.symm

/-! ### Standardization of `blockFiber π m` onto `Equiv.Perm (Fin (blockA π m).card)` -/

/-- Reassembles a local permutation `σ` of `Fin (blockA π m).card` into `blockFiber π m`. -/
def reassembleBlock {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n)
    (σ : Equiv.Perm (Fin (blockA π m).card)) : Equiv.Perm (Fin n) :=
  let A := blockA π m; let V := A.image π
  have hV : V.card = A.card := Finset.card_image_of_injective A π.injective
  { toFun := fun j ↦
      if hj : j ∈ A then V.orderEmbOfFin hV (σ ((A.orderIsoOfFin rfl).symm ⟨j, hj⟩)) else π j
    invFun := fun y ↦
      if hy : y ∈ V then A.orderEmbOfFin rfl (σ.symm ((V.orderIsoOfFin hV).symm ⟨y, hy⟩))
      else π.symm y
    left_inv := fun j ↦ by
      by_cases hj : j ∈ A
      · simp only [hj, ↓reduceDIte, Finset.orderEmbOfFin_mem V hV _]
        have hsub : (⟨V.orderEmbOfFin hV (σ ((A.orderIsoOfFin rfl).symm ⟨j, hj⟩)),
            Finset.orderEmbOfFin_mem V hV _⟩ : ↥V) =
            V.orderIsoOfFin hV (σ ((A.orderIsoOfFin rfl).symm ⟨j, hj⟩)) := by ext; simp
        rw [hsub, (V.orderIsoOfFin hV).symm_apply_apply, σ.symm_apply_apply]
        exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
      · have hnotV : π j ∉ V := fun hmem ↦ by
          rcases Finset.mem_image.mp hmem with ⟨w, hwA, hw⟩; exact hj (π.injective hw ▸ hwA)
        simp only [hj, ↓reduceDIte, hnotV, π.symm_apply_apply]
    right_inv := fun y ↦ by
      by_cases hy : y ∈ V
      · simp only [hy, ↓reduceDIte, Finset.orderEmbOfFin_mem A rfl _]
        have hsub : (⟨A.orderEmbOfFin rfl (σ.symm ((V.orderIsoOfFin hV).symm ⟨y, hy⟩)),
            Finset.orderEmbOfFin_mem A rfl _⟩ : ↥A) =
            A.orderIsoOfFin rfl (σ.symm ((V.orderIsoOfFin hV).symm ⟨y, hy⟩)) := by ext; simp
        rw [hsub, (A.orderIsoOfFin rfl).symm_apply_apply, σ.apply_symm_apply]
        exact congrArg Subtype.val ((V.orderIsoOfFin hV).apply_symm_apply ⟨y, hy⟩)
      · have hnotA : π.symm y ∉ A := fun hmem ↦
          hy (π.apply_symm_apply y ▸ Finset.mem_image_of_mem π hmem)
        simp only [hy, ↓reduceDIte, hnotA, π.apply_symm_apply] }

theorem reassembleBlock_apply_orderEmb {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n)
    (σ : Equiv.Perm (Fin (blockA π m).card)) (a : Fin (blockA π m).card) :
    reassembleBlock π m σ ((blockA π m).orderEmbOfFin rfl a) =
      ((blockA π m).image π).orderEmbOfFin
        (Finset.card_image_of_injective _ π.injective) (σ a) := by
  let A := blockA π m; have hmem : A.orderEmbOfFin rfl a ∈ A := Finset.orderEmbOfFin_mem A rfl a
  change (if hj : A.orderEmbOfFin rfl a ∈ A then _ else _) = _
  simp only [hmem, ↓reduceDIte]
  have hsub : (⟨A.orderEmbOfFin rfl a, hmem⟩ : ↥A) = A.orderIsoOfFin rfl a := by ext; simp
  rw [hsub, (A.orderIsoOfFin rfl).symm_apply_apply a]

theorem reassembleBlock_apply_of_notMem {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n)
    (σ : Equiv.Perm (Fin (blockA π m).card)) {j : Fin n} (hj : j ∉ blockA π m) :
    reassembleBlock π m σ j = π j := by
  change (if h : j ∈ blockA π m then _ else _) = π j; simp only [hj, ↓reduceDIte]

theorem reassembleBlock_mem_blockFiber {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n)
    (σ : Equiv.Perm (Fin (blockA π m).card)) : reassembleBlock π m σ ∈ blockFiber π m :=
  mem_blockFiber.mpr fun _ hj ↦ reassembleBlock_apply_of_notMem π m σ hj

theorem reassembleBlock_injective {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) :
    Function.Injective (reassembleBlock π m) := fun σ₁ σ₂ h ↦ by
  ext a; have ha := congrFun (congrArg DFunLike.coe h) ((blockA π m).orderEmbOfFin rfl a)
  rw [reassembleBlock_apply_orderEmb, reassembleBlock_apply_orderEmb] at ha
  exact Fin.val_eq_of_eq (((blockA π m).image π).orderEmbOfFin
    (Finset.card_image_of_injective _ π.injective) |>.injective ha)

theorem exists_reassembleBlock_of_mem_blockFiber {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m : Fin n}
    (hτ : τ ∈ blockFiber π m) :
    ∃ σ : Equiv.Perm (Fin (blockA π m).card), reassembleBlock π m σ = τ := by
  let A := blockA π m; let V := A.image π
  have hV : V.card = A.card := Finset.card_image_of_injective A π.injective
  have himg : A.image τ = V := image_blockA_eq_of_mem_blockFiber hτ
  let f : Fin A.card → Fin A.card := fun a ↦
    (V.orderIsoOfFin hV).symm ⟨τ (A.orderEmbOfFin rfl a),
      himg ▸ Finset.mem_image_of_mem τ (Finset.orderEmbOfFin_mem A rfl a)⟩
  have hinj : Function.Injective f := fun a₁ a₂ h ↦ by
    have h1 := congrArg (fun x ↦ ((V.orderIsoOfFin hV x) : Fin n)) h
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact (A.orderEmbOfFin rfl).injective (τ.injective h1)
  let σ : Equiv.Perm (Fin A.card) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, Equiv.ext fun j ↦ ?_⟩; by_cases hj : j ∈ A
  · obtain ⟨a, rfl⟩ : ∃ a, A.orderEmbOfFin rfl a = j := ⟨(A.orderIsoOfFin rfl).symm ⟨j, hj⟩,
      congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)⟩
    rw [reassembleBlock_apply_orderEmb]
    exact congrArg Subtype.val ((V.orderIsoOfFin hV).apply_symm_apply _)
  · rw [reassembleBlock_apply_of_notMem π m σ hj, mem_blockFiber.mp hτ j hj]

/-- Outer-element admissibility condition on standardized indices `(a, b)` inside `blockA π m`. -/
def OuterAllowed {n : ℕ} (B S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (m : Fin n)
    (a b : Fin (blockA π m).card) : Prop :=
  let e := (blockA π m).orderEmbOfFin rfl
  ((3, 0) ∈ B → ∀ t : Fin n, m < t → π t < π m → t < e b) ∧
    (∀ t : Fin n, m < t → (∃ s < m, π s ≤ π t) →
      (#{w ∈ ({a, b} : Finset (Fin (blockA π m).card)) | e w < t}, 2) ∉ S)

theorem outerAllowed_def {n : ℕ} (B S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (m : Fin n)
    (a b : Fin (blockA π m).card) :
    OuterAllowed B S π m a b ↔
      ((3, 0) ∈ B → ∀ t : Fin n, m < t → π t < π m → t < (blockA π m).orderEmbOfFin rfl b) ∧
        (∀ t : Fin n, m < t → (∃ s < m, π s ≤ π t) →
          (#{w ∈ ({a, b} : Finset (Fin (blockA π m).card)) |
            (blockA π m).orderEmbOfFin rfl w < t}, 2) ∉ S) := by rfl

instance instDecidableOuterAllowed {n : ℕ} (B S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (m : Fin n) (a b : Fin (blockA π m).card) : Decidable (OuterAllowed B S π m a b) :=
  decidable_of_iff _ (outerAllowed_def B S π m a b).symm

/-- Count of `(12, S)` occurrences `(a, b)` in `σ : Equiv.Perm (Fin k)` satisfying `P a b`. -/
def occ12WithOuter {k : ℕ} (P : Fin k → Fin k → Prop) [∀ a b, Decidable (P a b)]
    (S : Finset (ℕ × ℕ)) (σ : Equiv.Perm (Fin k)) : ℕ :=
  #{p : Fin k × Fin k | IsOcc12 S σ p.1 p.2 ∧ P p.1 p.2}

/-- Count of `(21, S)` occurrences `(a, b)` in `σ : Equiv.Perm (Fin k)` satisfying `P a b`. -/
def occ21WithOuter {k : ℕ} (P : Fin k → Fin k → Prop) [∀ a b, Decidable (P a b)]
    (S : Finset (ℕ × ℕ)) (σ : Equiv.Perm (Fin k)) : ℕ :=
  #{p : Fin k × Fin k | IsOcc21 S σ p.1 p.2 ∧ P p.1 p.2}

private lemma isOcc_reassembleBlock_aux {n : ℕ} {B S : Finset (ℕ × ℕ)}
    {π : Equiv.Perm (Fin n)} {m : Fin n} (hm : π.IsLeftToRightMinAt m)
    (σ : Equiv.Perm (Fin (blockA π m).card)) (a b : Fin (blockA π m).card) :
    let τ := reassembleBlock π m σ; let e := (blockA π m).orderEmbOfFin rfl
    (τ.IsLeftToRightMinAt m ∧ e a ∈ blockA τ m ∧ e b ∈ blockA τ m ∧ e a < e b ∧
        (∀ t ∈ blockA τ m, t ≠ e a → t ≠ e b → boxCoord {e a, e b} τ t ∉ S) ∧
        ((3, 0) ∈ B → ∀ t : Fin n, m < t → τ t < τ m → t < e b) ∧
        (∀ t : Fin n, m < t → (∃ s < m, τ s ≤ τ t) →
          (#{w ∈ ({e a, e b} : Finset (Fin n)) | w < t}, 2) ∉ S)) ↔
      (a < b ∧ (∀ c, c ≠ a → c ≠ b → boxCoord {a, b} σ c ∉ S) ∧ OuterAllowed B S π m a b) := by
  let τ := reassembleBlock π m σ
  have hτF : τ ∈ blockFiber π m := reassembleBlock_mem_blockFiber π m σ
  have hτm : τ.IsLeftToRightMinAt m := (isLtrMinAt_iff_of_mem_blockFiber hτF m).mpr hm
  have hAeq : blockA τ m = blockA π m := blockA_eq_of_mem_blockFiber hτF
  let A := blockA π m; let e := A.orderEmbOfFin rfl
  let ev := (A.image π).orderEmbOfFin (Finset.card_image_of_injective A π.injective)
  have hcard_lt : ∀ t : Fin n,
      #{w ∈ ({e a, e b} : Finset (Fin n)) | w < t} =
        #{w ∈ ({a, b} : Finset (Fin A.card)) | e w < t} := fun t ↦ by
    rw [← show ({a, b} : Finset (Fin A.card)).image e = {e a, e b} by simp,
      Finset.filter_image, Finset.card_image_of_injective _ e.injective]
  have hbox_in : ∀ c : Fin A.card, boxCoord {e a, e b} τ (e c) = boxCoord {a, b} σ c := fun c ↦ by
    rw [boxCoord_def, boxCoord_def, hcard_lt (e c)]; congr 1
    · congr 1; exact Finset.filter_congr fun _ _ ↦ e.lt_iff_lt
    · rw [← show ({a, b} : Finset (Fin A.card)).image e = {e a, e b} by simp,
        Finset.filter_image, Finset.card_image_of_injective _ e.injective]
      congr 1; refine Finset.filter_congr fun w _ ↦ ?_
      dsimp only [τ, e]; rw [reassembleBlock_apply_orderEmb, reassembleBlock_apply_orderEmb]
      exact ev.lt_iff_lt
  have hB_iff : ((3, 0) ∈ B → ∀ t : Fin n, m < t → τ t < τ m → t < e b) ↔
      ((3, 0) ∈ B → ∀ t : Fin n, m < t → π t < π m → t < e b) :=
    imp_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_left (below_ltrMin_iff_of_mem_blockFiber hτF hm)
  have hC_iff : (∀ t : Fin n, m < t → (∃ s < m, τ s ≤ τ t) →
        (#{w ∈ ({e a, e b} : Finset (Fin n)) | w < t}, 2) ∉ S) ↔
      (∀ t : Fin n, m < t → (∃ s < m, π s ≤ π t) →
        (#{w ∈ ({a, b} : Finset (Fin A.card)) | e w < t}, 2) ∉ S) :=
    forall_congr' fun t ↦ imp_congr_right fun _ ↦ by
      rw [hcard_lt t]; exact imp_congr_left (caseC_iff_of_mem_blockFiber hτF hm)
  dsimp only; rw [hAeq, outerAllowed_def]
  refine ⟨fun ⟨_, _, _, hab, hno, h1, h2⟩ ↦ ⟨e.lt_iff_lt.mp hab, fun c hca hcb ↦ ?_,
      hB_iff.mp h1, hC_iff.mp h2⟩,
    fun ⟨hab, hno, h1, h2⟩ ↦ ⟨hτm, Finset.orderEmbOfFin_mem A rfl a,
      Finset.orderEmbOfFin_mem A rfl b, e.lt_iff_lt.mpr hab, fun t htA htu htv ↦ ?_,
      hB_iff.mpr h1, hC_iff.mpr h2⟩⟩
  · rw [← hbox_in c]; exact hno (e c) (Finset.orderEmbOfFin_mem A rfl c)
      (fun h ↦ hca (e.injective h)) (fun h ↦ hcb (e.injective h))
  · let c : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨t, htA⟩
    have hec : e c = t := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
    rw [← hec, hbox_in c]
    exact hno c (fun h ↦ htu (hec ▸ congrArg e h)) (fun h ↦ htv (hec ▸ congrArg e h))

theorem occAt_reassembleBlock {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    {π : Equiv.Perm (Fin n)} {m : Fin n} (hm : π.IsLeftToRightMinAt m)
    (σ : Equiv.Perm (Fin (blockA π m).card)) :
    occ123At (liftShading B S) (reassembleBlock π m σ) m =
        occ12WithOuter (OuterAllowed B S π m) S σ ∧
      occ132At (liftShading B S) (reassembleBlock π m σ) m =
        occ21WithOuter (OuterAllowed B S π m) S σ := by
  let A := blockA π m; let e := A.orderEmbOfFin rfl
  let ev := (A.image π).orderEmbOfFin (Finset.card_image_of_injective A π.injective)
  have hAeq : blockA (reassembleBlock π m σ) m = A :=
    blockA_eq_of_mem_blockFiber (reassembleBlock_mem_blockFiber π m σ)
  have hbij_card : ∀ (Q : Fin n → Fin n → Prop) [∀ u v, Decidable (Q u v)]
      (Q' : Fin A.card → Fin A.card → Prop) [∀ a b, Decidable (Q' a b)],
      (∀ u v, Q u v → u ∈ A ∧ v ∈ A) → (∀ a b, Q (e a) (e b) ↔ Q' a b) →
      #{p : Fin n × Fin n | Q p.1 p.2} = #{p : Fin A.card × Fin A.card | Q' p.1 p.2} :=
    fun Q _ Q' _ hmem hiff ↦ (Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff p.1 p.2).mpr (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
      (fun ⟨u, v⟩ hq ↦ by
        have hocc := (Finset.mem_filter.mp hq).2; rcases hmem u v hocc with ⟨huA, hvA⟩
        let a := (A.orderIsoOfFin rfl).symm ⟨u, huA⟩; let b := (A.orderIsoOfFin rfl).symm ⟨v, hvA⟩
        have hea : e a = u := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
        have heb : e b = v := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hiff a b).mp (hea.symm ▸ heb.symm ▸ hocc)⟩, Prod.ext hea heb⟩)).symm
  have hord : ∀ a b, reassembleBlock π m σ (e a) < reassembleBlock π m σ (e b) ↔ σ a < σ b :=
    fun a b ↦ by
      dsimp only [e]; rw [reassembleBlock_apply_orderEmb, reassembleBlock_apply_orderEmb]
      exact ev.lt_iff_lt
  constructor
  · rw [occ123At, occ12WithOuter]
    refine hbij_card (fun u v ↦ IsOcc123 (liftShading B S) (reassembleBlock π m σ) m u v)
      (fun a b ↦ IsOcc12 S σ a b ∧ OuterAllowed B S π m a b) (fun u v h ↦ by
        rcases (isOcc123_liftShading_iff hB0 hB1 _ m u v).mp h with ⟨_, hu, hv, _⟩
        exact ⟨hAeq ▸ hu, hAeq ▸ hv⟩) fun a b ↦ ?_
    rw [isOcc123_liftShading_iff hB0 hB1, isOcc12_def, ← hord a b]
    have haux := isOcc_reassembleBlock_aux (B := B) (S := S) hm σ a b
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
        let ⟨ha, hno, hout⟩ := haux.mp ⟨h1, h2, h3, h4, h6, h7, h8⟩; ⟨⟨ha, h5, hno⟩, hout⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦
        let ⟨k1, k2, k3, k4, k6, k7, k8⟩ := haux.mpr ⟨h1, h3, h4⟩; ⟨k1, k2, k3, k4, h2, k6, k7, k8⟩⟩
  · rw [occ132At, occ21WithOuter]
    refine hbij_card (fun u v ↦ IsOcc132 (liftShading B S) (reassembleBlock π m σ) m u v)
      (fun a b ↦ IsOcc21 S σ a b ∧ OuterAllowed B S π m a b) (fun u v h ↦ by
        rcases (isOcc132_liftShading_iff hB0 hB1 _ m u v).mp h with ⟨_, hu, hv, _⟩
        exact ⟨hAeq ▸ hu, hAeq ▸ hv⟩) fun a b ↦ ?_
    rw [isOcc132_liftShading_iff hB0 hB1, isOcc21_def, ← hord b a]
    have haux := isOcc_reassembleBlock_aux (B := B) (S := S) hm σ a b
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
        let ⟨ha, hno, hout⟩ := haux.mp ⟨h1, h2, h3, h4, h6, h7, h8⟩; ⟨⟨ha, h5, hno⟩, hout⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦
        let ⟨k1, k2, k3, k4, k6, k7, k8⟩ := haux.mpr ⟨h1, h3, h4⟩; ⟨k1, k2, k3, k4, h2, k6, k7, k8⟩⟩

/-- Standardized block-level joint-symmetry reduction for `liftShading B S`. -/
theorem isJointlyEquidistributed_liftShading_of_outerAllowed_symm {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    (hsym : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (m : Fin n), π.IsLeftToRightMinAt m →
      ∀ c₁ c₂ : ℕ,
        #{σ : Equiv.Perm (Fin (blockA π m).card) |
            occ12WithOuter (OuterAllowed B S π m) S σ = c₁ ∧
              occ21WithOuter (OuterAllowed B S π m) S σ = c₂} =
          #{σ : Equiv.Perm (Fin (blockA π m).card) |
            occ12WithOuter (OuterAllowed B S π m) S σ = c₂ ∧
              occ21WithOuter (OuterAllowed B S π m) S σ = c₁}) :
    IsJointlyEquidistributed123And132 (liftShading B S) := by
  refine isJointlyEquidistributed123And132_of_blockFiber hB0 hB1 fun n π m hm c₁ c₂ ↦ ?_
  have hbij : ∀ x y : ℕ,
      #{τ ∈ blockFiber π m |
          occ123At (liftShading B S) τ m = x ∧ occ132At (liftShading B S) τ m = y} =
        #{σ : Equiv.Perm (Fin (blockA π m).card) |
          occ12WithOuter (OuterAllowed B S π m) S σ = x ∧
            occ21WithOuter (OuterAllowed B S π m) S σ = y} := fun x y ↦
    (Finset.card_bij (fun σ _ ↦ reassembleBlock π m σ)
      (fun σ hσ ↦ by
        rw [Finset.mem_filter] at hσ ⊢
        have hocc := occAt_reassembleBlock (B := B) (S := S) hB0 hB1 hm σ
        exact ⟨reassembleBlock_mem_blockFiber π m σ, hocc.1.trans hσ.2.1, hocc.2.trans hσ.2.2⟩)
      (fun _ _ _ _ h ↦ reassembleBlock_injective π m h)
      (fun τ hτ ↦ by
        rw [Finset.mem_filter] at hτ
        obtain ⟨σ, rfl⟩ := exists_reassembleBlock_of_mem_blockFiber hτ.1
        have hocc := occAt_reassembleBlock (B := B) (S := S) hB0 hB1 hm σ
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hocc.1.symm.trans hτ.2.1, hocc.2.symm.trans hτ.2.2⟩, rfl⟩)).symm
  rw [hbij c₁ c₂, hbij c₂ c₁, hsym n π m hm c₁ c₂]

/-! ### Standardized block tools: swap sums, value complementation, and monotone cutoffs -/

/-- Universal transposition sum equality for `occ12WithOuter` and `occ21WithOuter`. -/
theorem sum_occ12WithOuter_eq_occ21WithOuter {k : ℕ} (P : Fin k → Fin k → Prop)
    [∀ a b, Decidable (P a b)] (S : Finset (ℕ × ℕ)) :
    (∑ σ : Equiv.Perm (Fin k), occ12WithOuter P S σ) =
      ∑ σ : Equiv.Perm (Fin k), occ21WithOuter P S σ := by
  simp only [occ12WithOuter, occ21WithOuter, Finset.card_filter]
  rw [Finset.sum_comm, @Finset.sum_comm _ _ (Equiv.Perm (Fin k))]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun σ ↦ ?_
  change (if IsOcc12 S σ a b ∧ P a b then 1 else 0) =
    if IsOcc21 S (σ * Equiv.swap a b) a b ∧ P a b then 1 else 0
  simp [isOcc21_mul_swap_iff]

/-- At-most-one-per-block equidistribution criterion on `Equiv.Perm (Fin k)`. -/
theorem occWithOuter_symm_of_occ_le_one {k : ℕ} (P : Fin k → Fin k → Prop)
    [∀ a b, Decidable (P a b)] {S : Finset (ℕ × ℕ)}
    (h12 : ∀ σ : Equiv.Perm (Fin k), σ.meshCount (pat12 S) ≤ 1)
    (h21 : ∀ σ : Equiv.Perm (Fin k), σ.meshCount (pat21 S) ≤ 1) (c₁ c₂ : ℕ) :
    #{σ : Equiv.Perm (Fin k) | occ12WithOuter P S σ = c₁ ∧ occ21WithOuter P S σ = c₂} =
      #{σ : Equiv.Perm (Fin k) | occ12WithOuter P S σ = c₂ ∧ occ21WithOuter P S σ = c₁} := by
  refine card_filter_symm_of_le_one_of_sum_eq Finset.univ
    (occ12WithOuter P S) (occ21WithOuter P S)
    (fun σ _ ↦ ?_) (fun σ _ ↦ ?_) (sum_occ12WithOuter_eq_occ21WithOuter P S) c₁ c₂
  · exact (Finset.card_le_card fun p hp ↦ mem_occ12Finset.mpr
      (Finset.mem_filter.mp hp).2.1).trans (by rw [← meshOccCount_pat12_eq_card]; exact h12 σ)
  · exact (Finset.card_le_card fun p hp ↦ mem_occ21Finset.mpr
      (Finset.mem_filter.mp hp).2.1).trans (by rw [← meshOccCount_pat21_eq_card]; exact h21 σ)

/-- Value complementation `Fin.revPerm * σ` swaps `occ12WithOuter P S` and
`occ21WithOuter P (horizFlip2 S)` for any outer predicate `P`. -/
theorem occWithOuter_revPerm_mul {k : ℕ} (P : Fin k → Fin k → Prop) [∀ a b, Decidable (P a b)]
    {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) (σ : Equiv.Perm (Fin k)) :
    occ12WithOuter P S ((Fin.revPerm : Equiv.Perm (Fin k)) * σ) =
        occ21WithOuter P (horizFlip2 S) σ ∧
      occ21WithOuter P S ((Fin.revPerm : Equiv.Perm (Fin k)) * σ) =
        occ12WithOuter P (horizFlip2 S) σ := by
  let σ' := (Fin.revPerm : Equiv.Perm (Fin k)) * σ
  have hbox : ∀ {a b t : Fin k}, a < b → t ≠ a → t ≠ b →
      (boxCoord {a, b} σ' t ∈ S ↔ boxCoord {a, b} σ t ∈ horizFlip2 S) :=
    fun {a b t} hab hta htb ↦ by
      have hpart : #{s ∈ ({a, b} : Finset (Fin k)) | σ' s < σ' t} +
          #{s ∈ ({a, b} : Finset (Fin k)) | σ s < σ t} = 2 := by
        rw [Finset.filter_congr (s := ({a, b} : Finset (Fin k))) (q := fun s ↦ ¬ (σ s < σ t))
          fun s hs ↦ by
            have hne : σ s ≠ σ t := fun h ↦ by
              rcases Finset.mem_insert.mp hs with rfl | hs'
              · exact hta (σ.injective h).symm
              · exact htb (Finset.mem_singleton.mp hs' ▸ (σ.injective h).symm)
            change (σ s).rev < (σ t).rev ↔ ¬ (σ s < σ t); rw [Fin.rev_lt_rev]
            exact ⟨not_lt_of_gt, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne.symm⟩,
          add_comm, Finset.card_filter_add_card_filter_not, Finset.card_pair (ne_of_lt hab)]
      have hy2 : (boxCoord {a, b} σ t).2 ≤ 2 :=
        (boxCoord_snd_le_card {a, b} σ t).trans (Finset.card_pair (ne_of_lt hab)).le
      rw [boxCoord_def] at hy2
      rw [boxCoord_def, boxCoord_def]
      rw [show #{s ∈ ({a, b} : Finset (Fin k)) | σ' s < σ' t} =
        2 - #{s ∈ ({a, b} : Finset (Fin k)) | σ s < σ t} by omega]
      change _ ↔ _ ∈ S.image (fun b ↦ (b.1, 2 - b.2))
      simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
      refine ⟨fun hmem ↦ ⟨_, _, hmem, rfl, by dsimp at hy2; omega⟩,
        fun ⟨x, y, hxy, hx, hy⟩ ↦ ?_⟩
      have hcy := (hS (x, y) hxy).2; convert hxy using 2; exacts [hx.symm, by omega]
  constructor <;> [simp only [occ12WithOuter, occ21WithOuter];
      simp only [occ21WithOuter, occ12WithOuter]] <;> congr 1 <;> ext ⟨a, b⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOcc12_def, isOcc21_def]
  · refine and_congr_left fun _ ↦ and_congr_right fun hab ↦ ?_
    change ((σ a).rev < (σ b).rev ∧ _) ↔ _; rw [Fin.rev_lt_rev]
    exact and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun hta ↦
      imp_congr_right fun htb ↦ not_congr (hbox hab hta htb)
  · refine and_congr_left fun _ ↦ and_congr_right fun hab ↦ ?_
    change ((σ b).rev < (σ a).rev ∧ _) ↔ _; rw [Fin.rev_lt_rev]
    exact and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun hta ↦
      imp_congr_right fun htb ↦ not_congr (hbox hab hta htb)

/-- Any downward-closed predicate on `Fin k` is equivalent to `x.val < #{a | p a}`. -/
theorem downward_iff_val_lt {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (hdown : ∀ a b : Fin k, a ≤ b → p b → p a) (x : Fin k) :
    p x ↔ x.val < #{a : Fin k | p a} := by
  have hcard_le : #{a : Fin k | a ≤ x} = x.val + 1 := (Finset.card_bij (fun a _ ↦ a.val)
    (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2))
    (fun _ _ _ _ h ↦ Fin.ext h) fun i hi ↦ ⟨⟨i, (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi)).trans_lt x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩, rfl⟩).trans (Finset.card_range (x.val + 1))
  have hcard_lt : #{a : Fin k | a < x} = x.val := (Finset.card_bij (fun a _ ↦ a.val)
    (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans x.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩).trans
        (Finset.card_range x.val)
  refine ⟨fun hpx ↦ ?_, fun hlt ↦ by_contra fun hnpx ↦ ?_⟩
  · have hle : #{a : Fin k | a ≤ x} ≤ #{a : Fin k | p a} :=
      Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hdown a x (Finset.mem_filter.mp ha).2 hpx⟩
    omega
  · have hle : #{a : Fin k | p a} ≤ #{a : Fin k | a < x} :=
      Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_not_ge fun hxa ↦ hnpx (hdown x a hxa (Finset.mem_filter.mp ha).2)⟩
    omega

/-- Any upward-closed predicate on `Fin k` is equivalent to `#{a | ¬ q a} ≤ x.val`. -/
theorem upward_iff_le_val {k : ℕ} (q : Fin k → Prop) [DecidablePred q]
    (hup : ∀ a b : Fin k, a ≤ b → q a → q b) (x : Fin k) :
    q x ↔ #{a : Fin k | ¬ q a} ≤ x.val := by
  have h := downward_iff_val_lt (fun a ↦ ¬ q a) (fun a b hab hnb ha ↦ hnb (hup a b hab ha)) x
  exact ⟨fun hqx ↦ not_lt.mp (mt h.mpr (not_not.mpr hqx)),
    fun hle ↦ by_contra fun hnq ↦ not_lt_of_ge hle (h.mp hnq)⟩

end Papers.arxiv_2506_23148
