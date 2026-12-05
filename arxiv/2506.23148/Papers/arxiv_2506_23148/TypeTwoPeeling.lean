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

public import Papers.arxiv_2506_23148.TypeTwoBlocks
import Papers.arxiv_2506_23148.TypeFourSuffix
import Mathlib.GroupTheory.Perm.Option

/-!
# Block Multi-Occurrence Engines for `X^(2)_{11..13}` (`arXiv:2506.23148`, Section 3.2)

Formalizes the multi-occurrence per-block equidistribution engines of Subsection 3.2 of
Lv and Zhang (`arXiv:2506.23148`), uniformly for any border shading `B` with
`baseX2NoCorner ⊆ B ⊆ baseX2`:

- **Pairs `X^(2)_{11}` and `X^(2)_{12}` (Theorems 3.3 and 3.4)**:
  1. Exhibits `innerX2_eleven_block_multi_occ_witness` (`σ = 3124 ∈ S₄`, `π = 14235 ∈ S₅`),
     showing a single LTR-minimum block `A_i` can contain two occurrences of `(12, innerX2 11)`
     and `(123, shadingX2 11)`.
  2. Proves Theorems 3.3 and 3.4 via `σ ↦ σ⁻¹ * Fin.revPerm`, identifying constrained block
     occurrences of `innerX2 11` with `(adj21Count, adj12Count)` (`TypeFourSuffix`) and reducing
     `innerX2 12 = horizFlip2 (innerX2 11)` via value complementation.
- **Lemma 3.5 (`lem_box_X2`) and Pair `X^(2)_{13}` (Theorem 3.6)**:
  Constructs the last-index peeling bijection `boxInvol` via `snocPerm`, swapping constrained
  `(12, innerX2 13)` and `(21, innerX2 13)` counts for every right-endpoint predicate `Q`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Private block-occurrence polynomial telescoping bridge -/

private def pairOcc12 {k : ℕ} (P : Fin k → Fin k → Prop) [∀ a b, Decidable (P a b)]
    (S : Finset (ℕ × ℕ)) (σ : Equiv.Perm (Fin k)) : ℕ :=
  #{p : Fin k × Fin k | IsOcc12 S σ p.1 p.2 ∧ P p.1 p.2}

private def pairOcc21 {k : ℕ} (P : Fin k → Fin k → Prop) [∀ a b, Decidable (P a b)]
    (S : Finset (ℕ × ℕ)) (σ : Equiv.Perm (Fin k)) : ℕ :=
  #{p : Fin k × Fin k | IsOcc21 S σ p.1 p.2 ∧ P p.1 p.2}

private lemma pairOcc_congr_lt {k : ℕ} {P Q : Fin k → Fin k → Prop}
    [∀ a b, Decidable (P a b)] [∀ a b, Decidable (Q a b)] {S : Finset (ℕ × ℕ)}
    (hPQ : ∀ {a b : Fin k}, a < b → (P a b ↔ Q a b)) :
    (∀ σ, pairOcc12 P S σ = pairOcc12 Q S σ) ∧ (∀ σ, pairOcc21 P S σ = pairOcc21 Q S σ) := by
  constructor <;> intro σ <;> [simp only [pairOcc12]; simp only [pairOcc21]] <;>
    congr 1 <;> ext ⟨a, b⟩ <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · exact and_congr_right fun h ↦ hPQ ((isOcc12_def _ _ _ _).mp h).1
  · exact and_congr_right fun h ↦ hPQ ((isOcc21_def _ _ _ _).mp h).1

private def locOcc123At {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (m : Fin n) : ℕ :=
  #{p : Fin n × Fin n | IsOcc123 R π m p.1 p.2}

private def locOcc132At {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (m : Fin n) : ℕ :=
  #{p : Fin n × Fin n | IsOcc132 R π m p.1 p.2}

private lemma sum_locOccAt {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    (∑ m : Fin n, locOcc123At R π m = π.meshCount (pat123 R)) ∧
      (∑ m : Fin n, locOcc132At R π m = π.meshCount (pat132 R)) := by
  have hprod : ∀ (Q : Fin n → Fin n → Fin n → Prop) [∀ a b c, Decidable (Q a b c)],
      (∑ m : Fin n, #{p : Fin n × Fin n | Q m p.1 p.2}) =
        #{p : Fin n × Fin n × Fin n | Q p.1 p.2.1 p.2.2} := fun Q _ ↦ by
    simp only [Finset.card_filter]; rw [← Finset.sum_product']
    exact Finset.sum_bij (fun x _ ↦ (x.1, x.2.1, x.2.2)) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1
        (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2))
      (fun ⟨a, b, c⟩ _ ↦ ⟨(a, (b, c)), Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  exact ⟨(hprod (IsOcc123 R π)).trans (by rw [meshOccCount_pat123_eq_card]; congr 1; ext p; simp),
    (hprod (IsOcc132 R π)).trans (by rw [meshOccCount_pat132_eq_card]; congr 1; ext p; simp)⟩

private lemma locOccAt_eq_zero_of_not_ltrMin {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) {π : Equiv.Perm (Fin n)} {m : Fin n}
    (hm : ¬ π.IsLeftToRightMinAt m) :
    locOcc123At (liftShading B S) π m = 0 ∧ locOcc132At (liftShading B S) π m = 0 := by
  constructor <;> [rw [locOcc123At]; rw [locOcc132At]] <;>
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] <;> rintro ⟨u, v⟩ _ hocc
  · exact hm ((isOcc123_liftShading_iff hB0 hB1 π m u v).mp hocc).1
  · exact hm ((isOcc132_liftShading_iff hB0 hB1 π m u v).mp hocc).1

private lemma fiber_outer_invariance {n : ℕ} {π τ : Equiv.Perm (Fin n)} {m m' t : Fin n}
    (hτ : τ ∈ blockFiber π m) (hm' : π.IsLeftToRightMinAt m') :
    (τ t < τ m' ↔ π t < π m') ∧ ((∃ s < m', τ s ≤ τ t) ↔ (∃ s < m', π s ≤ π t)) := by
  have h1 : ∀ {ω₁ ω₂ : Equiv.Perm (Fin n)}, ω₂ ∈ blockFiber ω₁ m → ω₁.IsLeftToRightMinAt m' →
      ω₁ t < ω₁ m' → ω₂ t < ω₂ m' := fun {ω₁ ω₂} hω hmin hlt ↦ by
    have hm'_not : m' ∉ blockA ω₁ m := fun h ↦ not_isLtrMinAt_of_mem_blockA h hmin
    rw [mem_blockFiber.mp hω m' hm'_not]; by_cases htA : t ∈ blockA ω₁ m
    · have htA2 : t ∈ blockA ω₂ m := blockA_eq_of_mem_blockFiber hω ▸ htA
      rcases lt_trichotomy m' m with hm'm | rfl | hmm'
      · exact ((mem_blockA.mp htA2).2.2 m' hm'm).trans_eq (mem_blockFiber.mp hω m' hm'_not)
      · exact absurd (mem_blockA.mp htA).2.1 (not_lt_of_gt hlt)
      · exact absurd (hmin m hmm') (not_lt_of_gt (hlt.trans' (mem_blockA.mp htA).2.1))
    · rwa [mem_blockFiber.mp hω t htA]
  have h2 : ∀ {ω₁ ω₂ : Equiv.Perm (Fin n)}, ω₂ ∈ blockFiber ω₁ m →
      (∃ s < m', ω₁ s ≤ ω₁ t) → (∃ s < m', ω₂ s ≤ ω₂ t) := by
    rintro ω₁ ω₂ hω ⟨s, hsm', hst⟩; by_cases htA : t ∈ blockA ω₁ m
    · rcases lt_trichotomy m' m with hm'm | rfl | hmm'
      · exact absurd ((mem_blockA.mp htA).2.2 s (hsm'.trans hm'm)) (not_lt_of_ge hst)
      · exact absurd ((mem_blockA.mp htA).2.2 s hsm') (not_lt_of_ge hst)
      · exact ⟨m, hmm', (mem_blockA.mp (blockA_eq_of_mem_blockFiber hω ▸ htA)).2.1.le⟩
    · rw [mem_blockFiber.mp hω t htA]; by_cases hsA : s ∈ blockA ω₁ m
      · have hωm := mem_blockFiber.mp hω m (fun h ↦ lt_irrefl m (mem_blockA.mp h).1)
        exact ⟨m, (mem_blockA.mp hsA).1.trans hsm',
          hωm.symm ▸ ((mem_blockA.mp hsA).2.1.le.trans hst)⟩
      · exact ⟨s, hsm', (mem_blockFiber.mp hω s hsA).symm ▸ hst⟩
  exact ⟨⟨h1 (mem_blockFiber_symm hτ) ((isLtrMinAt_iff_of_mem_blockFiber hτ m').mpr hm'),
      h1 hτ hm'⟩, ⟨h2 (mem_blockFiber_symm hτ), h2 hτ⟩⟩

private lemma locOccAt_eq_of_mem_blockFiber {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    {π τ : Equiv.Perm (Fin n)} {m m' : Fin n} (hτ : τ ∈ blockFiber π m) (hne : m' ≠ m) :
    locOcc123At (liftShading B S) τ m' = locOcc123At (liftShading B S) π m' ∧
      locOcc132At (liftShading B S) τ m' = locOcc132At (liftShading B S) π m' := by
  by_cases hm' : π.IsLeftToRightMinAt m'
  · have hτm' : τ.IsLeftToRightMinAt m' := (isLtrMinAt_iff_of_mem_blockFiber hτ m').mpr hm'
    have hAeq : blockA τ m' = blockA π m' := blockA_other_eq_of_mem_blockFiber hτ hm'
    have hval : ∀ w ∈ blockA π m', τ w = π w := fun w hw ↦
      mem_blockFiber.mp hτ w (Finset.disjoint_left.mp (disjoint_blockA_of_ne hne) hw)
    have hbox : ∀ {u v t : Fin n}, u ∈ blockA π m' → v ∈ blockA π m' → t ∈ blockA π m' →
        boxCoord {u, v} τ t = boxCoord {u, v} π t := fun {u v t} hu hv ht ↦ by
      rw [boxCoord_def, boxCoord_def, hval t ht]; congr 2
      exact Finset.filter_congr fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · rw [hval s hu]
        · rw [Finset.mem_singleton.mp hs', hval v hv]
    constructor <;> [simp only [locOcc123At]; simp only [locOcc132At]] <;> congr 1 <;>
      ext ⟨u, v⟩ <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isOcc123_liftShading_iff hB0 hB1, isOcc132_liftShading_iff hB0 hB1, hτm', hm', hAeq] <;>
      refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ ?_ <;>
      (rw [hval u hu, hval v hv]; refine and_congr_right fun _ ↦
        and_congr (forall_congr' fun t ↦ imp_congr_right fun ht ↦ imp_congr_right fun _ ↦
          imp_congr_right fun _ ↦ by rw [hbox hu hv ht])
          (and_congr (imp_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦
            imp_congr_left (fiber_outer_invariance (t := t) hτ hm').1)
            (forall_congr' fun t ↦ imp_congr_right fun _ ↦
              imp_congr_left (fiber_outer_invariance (t := t) hτ hm').2)))
  · have hτm' : ¬ τ.IsLeftToRightMinAt m' :=
      fun h ↦ hm' ((isLtrMinAt_iff_of_mem_blockFiber hτ m').mp h)
    rw [(locOccAt_eq_zero_of_not_ltrMin hB0 hB1 hm').1,
      (locOccAt_eq_zero_of_not_ltrMin hB0 hB1 hm').2,
      (locOccAt_eq_zero_of_not_ltrMin hB0 hB1 hτm').1,
      (locOccAt_eq_zero_of_not_ltrMin hB0 hB1 hτm').2]
    exact ⟨rfl, rfl⟩

private lemma locOccAt_reassembleBlock {n : ℕ} {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) {π : Equiv.Perm (Fin n)} {m : Fin n}
    (hm : π.IsLeftToRightMinAt m) (σ : Equiv.Perm (Fin (blockA π m).card)) :
    locOcc123At (liftShading B S) (reassembleBlock π m σ) m =
        pairOcc12 (OuterAllowed B S π m) S σ ∧
      locOcc132At (liftShading B S) (reassembleBlock π m σ) m =
        pairOcc21 (OuterAllowed B S π m) S σ := by
  let τ := reassembleBlock π m σ; let A := blockA π m; let e := A.orderEmbOfFin rfl
  let ev := (A.image π).orderEmbOfFin (Finset.card_image_of_injective A π.injective)
  have hτF : τ ∈ blockFiber π m := reassembleBlock_mem_blockFiber π m σ
  have hτm : τ.IsLeftToRightMinAt m := (isLtrMinAt_iff_of_mem_blockFiber hτF m).mpr hm
  have hAeq : blockA τ m = A := blockA_eq_of_mem_blockFiber hτF
  have hcard_lt : ∀ (a b : Fin A.card) (t : Fin n),
      #{w ∈ ({e a, e b} : Finset (Fin n)) | w < t} =
        #{w ∈ ({a, b} : Finset (Fin A.card)) | e w < t} := fun a b t ↦ by
    rw [← show ({a, b} : Finset (Fin A.card)).image e = {e a, e b} by simp,
      Finset.filter_image, Finset.card_image_of_injective _ e.injective]
  have hord : ∀ a b, τ (e a) < τ (e b) ↔ σ a < σ b := fun a b ↦ by
    dsimp only [τ, e]; rw [reassembleBlock_apply_orderEmb, reassembleBlock_apply_orderEmb]
    exact ev.lt_iff_lt
  have hbox_in : ∀ a b c : Fin A.card, boxCoord {e a, e b} τ (e c) = boxCoord {a, b} σ c :=
    fun a b c ↦ by
      rw [boxCoord_def, boxCoord_def, hcard_lt a b (e c)]; congr 1
      · congr 1; exact Finset.filter_congr fun _ _ ↦ e.lt_iff_lt
      · rw [← show ({a, b} : Finset (Fin A.card)).image e = {e a, e b} by simp,
          Finset.filter_image, Finset.card_image_of_injective _ e.injective]
        congr 1; exact Finset.filter_congr fun w _ ↦ hord w c
  have haux : ∀ a b : Fin A.card,
      (τ.IsLeftToRightMinAt m ∧ e a ∈ blockA τ m ∧ e b ∈ blockA τ m ∧ e a < e b ∧
          (∀ t ∈ blockA τ m, t ≠ e a → t ≠ e b → boxCoord {e a, e b} τ t ∉ S) ∧
          ((3, 0) ∈ B → ∀ t : Fin n, m < t → τ t < τ m → t < e b) ∧
          (∀ t : Fin n, m < t → (∃ s < m, τ s ≤ τ t) →
            (#{w ∈ ({e a, e b} : Finset (Fin n)) | w < t}, 2) ∉ S)) ↔
        (a < b ∧ (∀ c, c ≠ a → c ≠ b → boxCoord {a, b} σ c ∉ S) ∧ OuterAllowed B S π m a b) :=
    fun a b ↦ by
      rw [hAeq, outerAllowed_def]
      refine ⟨fun ⟨_, _, _, hab, hno, h1, h2⟩ ↦
          ⟨e.lt_iff_lt.mp hab, fun c hca hcb ↦ hbox_in a b c ▸ hno (e c)
            (Finset.orderEmbOfFin_mem A rfl c) (fun h ↦ hca (e.injective h))
            (fun h ↦ hcb (e.injective h)),
          fun hB30 t hmt hlt ↦ h1 hB30 t hmt ((fiber_outer_invariance hτF hm).1.mpr hlt),
          fun t hmt hex ↦ by
            dsimp only [e] at hcard_lt; rw [← hcard_lt a b t]
            exact h2 t hmt ((fiber_outer_invariance hτF hm).2.mpr hex)⟩,
        fun ⟨hab, hno, h1, h2⟩ ↦
          ⟨hτm, Finset.orderEmbOfFin_mem A rfl a, Finset.orderEmbOfFin_mem A rfl b,
          e.lt_iff_lt.mpr hab, fun t htA htu htv ↦ by
            let c : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨t, htA⟩
            have hec : e c = t := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
            rw [← hec, hbox_in a b c]
            exact hno c (fun h ↦ htu (hec ▸ congrArg e h)) (fun h ↦ htv (hec ▸ congrArg e h)),
          fun hB30 t hmt hlt ↦ h1 hB30 t hmt ((fiber_outer_invariance hτF hm).1.mp hlt),
          fun t hmt hex ↦ by
            dsimp only [e]; rw [hcard_lt a b t]
            exact h2 t hmt ((fiber_outer_invariance hτF hm).2.mp hex)⟩⟩
  have hbij : ∀ (Q : Fin n → Fin n → Prop) [∀ u v, Decidable (Q u v)]
      (Q' : Fin A.card → Fin A.card → Prop) [∀ a b, Decidable (Q' a b)],
      (∀ u v, Q u v → u ∈ A ∧ v ∈ A) → (∀ a b, Q (e a) (e b) ↔ Q' a b) →
      #{p : Fin n × Fin n | Q p.1 p.2} = #{p : Fin A.card × Fin A.card | Q' p.1 p.2} :=
    fun Q _ Q' _ hmem hiff ↦ (Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff p.1 p.2).mpr (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
      (fun ⟨u, v⟩ hq ↦ by
        rcases hmem u v (Finset.mem_filter.mp hq).2 with ⟨huA, hvA⟩
        let a := (A.orderIsoOfFin rfl).symm ⟨u, huA⟩; let b := (A.orderIsoOfFin rfl).symm ⟨v, hvA⟩
        have hea : e a = u := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
        have heb : e b = v := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hiff a b).mp (hea.symm ▸ heb.symm ▸ (Finset.mem_filter.mp hq).2)⟩,
          Prod.ext hea heb⟩)).symm
  constructor
  · refine hbij (IsOcc123 (liftShading B S) τ m)
      (fun a b ↦ IsOcc12 S σ a b ∧ OuterAllowed B S π m a b) (fun u v h ↦ by
        rcases (isOcc123_liftShading_iff hB0 hB1 _ m u v).mp h with ⟨_, hu, hv, _⟩
        exact ⟨hAeq ▸ hu, hAeq ▸ hv⟩) fun a b ↦ ?_
    rw [isOcc123_liftShading_iff hB0 hB1, isOcc12_def, ← hord a b]
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
        let ⟨ha, hno, hout⟩ := (haux a b).mp ⟨h1, h2, h3, h4, h6, h7, h8⟩; ⟨⟨ha, h5, hno⟩, hout⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦
        let ⟨k1, k2, k3, k4, k6, k7, k8⟩ := (haux a b).mpr ⟨h1, h3, h4⟩
        ⟨k1, k2, k3, k4, h2, k6, k7, k8⟩⟩
  · refine hbij (IsOcc132 (liftShading B S) τ m)
      (fun a b ↦ IsOcc21 S σ a b ∧ OuterAllowed B S π m a b) (fun u v h ↦ by
        rcases (isOcc132_liftShading_iff hB0 hB1 _ m u v).mp h with ⟨_, hu, hv, _⟩
        exact ⟨hAeq ▸ hu, hAeq ▸ hv⟩) fun a b ↦ ?_
    rw [isOcc132_liftShading_iff hB0 hB1, isOcc21_def, ← hord b a]
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
        let ⟨ha, hno, hout⟩ := (haux a b).mp ⟨h1, h2, h3, h4, h6, h7, h8⟩; ⟨⟨ha, h5, hno⟩, hout⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦
        let ⟨k1, k2, k3, k4, k6, k7, k8⟩ := (haux a b).mpr ⟨h1, h3, h4⟩
        ⟨k1, k2, k3, k4, h2, k6, k7, k8⟩⟩

private lemma poly_symm_of_card_symm {α : Type*} [Fintype α] (f g : α → ℕ)
    (hsym : ∀ c₁ c₂ : ℕ, #{x : α | f x = c₁ ∧ g x = c₂} = #{x : α | f x = c₂ ∧ g x = c₁}) :
    (∑ x : α, (MvPolynomial.X 0 ^ f x * MvPolynomial.X 1 ^ g x : MvPolynomial (Fin 2) ℕ)) =
      ∑ x : α, (MvPolynomial.X 0 ^ g x * MvPolynomial.X 1 ^ f x : MvPolynomial (Fin 2) ℕ) := by
  have hcoef : ∀ a b c₁ c₂ : ℕ,
      (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℕ).coeff
        (Finsupp.single 0 c₁ + Finsupp.single 1 c₂) = if a = c₁ ∧ b = c₂ then 1 else 0 :=
    fun a b c₁ c₂ ↦ by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
          Finsupp.single 0 c₁ + Finsupp.single 1 c₂ ↔ a = c₁ ∧ b = c₂ := ⟨fun h ↦ by
        have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
        exact ⟨h0, h1⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
      simp [hiff]
  ext d
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp
  rw [hd, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp only [hcoef, ← Finset.card_filter]; simpa only [and_comm] using hsym (d 0) (d 1)

private lemma isJointlyEquidistributed_liftShading_of_pairOcc_symm {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    (hsym : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (m : Fin n), π.IsLeftToRightMinAt m →
      ∀ c₁ c₂ : ℕ,
        #{σ : Equiv.Perm (Fin (blockA π m).card) |
            pairOcc12 (OuterAllowed B S π m) S σ = c₁ ∧
              pairOcc21 (OuterAllowed B S π m) S σ = c₂} =
          #{σ : Equiv.Perm (Fin (blockA π m).card) |
            pairOcc12 (OuterAllowed B S π m) S σ = c₂ ∧
              pairOcc21 (OuterAllowed B S π m) S σ = c₁}) :
    IsJointlyEquidistributed123And132 (liftShading B S) := by
  let R := liftShading B S
  rw [← isJointlyEquidistributed_pat123_pat132_iff, isJointEquidistributed_def]; intro n k ℓ
  let factor (M : ℕ) (π : Equiv.Perm (Fin n)) (m : Fin n) : MvPolynomial (Fin 2) ℕ :=
    if m.val < M then MvPolynomial.X 0 ^ locOcc132At R π m * MvPolynomial.X 1 ^ locOcc123At R π m
    else MvPolynomial.X 0 ^ locOcc123At R π m * MvPolynomial.X 1 ^ locOcc132At R π m
  let hybPoly (M : ℕ) : MvPolynomial (Fin 2) ℕ :=
    ∑ π : Equiv.Perm (Fin n), ∏ m : Fin n, factor M π m
  have hstep : ∀ M : ℕ, M ≤ n → hybPoly M = hybPoly 0 := by
    intro M hMn; induction M with
    | zero => rfl
    | succ M ih =>
      rw [← ih (Nat.le_of_succ_le hMn)]; let m₀ : Fin n := ⟨M, hMn⟩
      let sig (π : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) :=
        fun j ↦ if j ∈ blockA π m₀ then none else some (π j)
      have hsig_iff : ∀ π τ : Equiv.Perm (Fin n), sig τ = sig π ↔ τ ∈ blockFiber π m₀ :=
        fun π τ ↦ ⟨fun heq ↦ mem_blockFiber.mpr fun j hjA ↦ by
          have hj := congrFun heq j; simp only [sig, hjA, ↓reduceIte] at hj
          split_ifs at hj; exact Option.some.inj hj,
          fun hτ ↦ funext fun j ↦ by
            simp only [sig, blockA_eq_of_mem_blockFiber hτ]
            split_ifs with hjA <;> [rfl; rw [mem_blockFiber.mp hτ j hjA]]⟩
      dsimp only [hybPoly]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π ↦ π.IsLeftToRightMinAt m₀),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π ↦ π.IsLeftToRightMinAt m₀)
          (fun π ↦ ∏ m : Fin n, factor M π m)]
      congr 1
      · let L := Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.IsLeftToRightMinAt m₀)
        rw [← Finset.sum_fiberwise_of_maps_to (g := sig) (t := L.image sig)
            (fun π hπ ↦ Finset.mem_image_of_mem sig hπ),
          ← Finset.sum_fiberwise_of_maps_to (g := sig) (t := L.image sig)
            (fun π hπ ↦ Finset.mem_image_of_mem sig hπ)]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨π₀, hπ₀L, rfl⟩ := Finset.mem_image.mp hs
        have hm₀ : π₀.IsLeftToRightMinAt m₀ := (Finset.mem_filter.mp hπ₀L).2
        have hfib_eq : L.filter (fun τ ↦ sig τ = sig π₀) = blockFiber π₀ m₀ := by
          ext τ; simp only [Finset.mem_filter, L, Finset.mem_univ, true_and, hsig_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isLtrMinAt_iff_of_mem_blockFiber h m₀).mpr hm₀, h⟩⟩
        rw [hfib_eq]
        let C : MvPolynomial (Fin 2) ℕ := ∏ m ∈ Finset.univ.erase m₀, factor M π₀ m
        have hprod : ∀ (K : ℕ) (f₀ f₁ : Equiv.Perm (Fin n) → ℕ),
            (∀ τ, factor K τ m₀ = MvPolynomial.X 0 ^ f₀ τ * MvPolynomial.X 1 ^ f₁ τ) →
            (∀ m ≠ m₀, (m.val < K) ↔ (m.val < M)) →
            ∀ τ ∈ blockFiber π₀ m₀, (∏ m : Fin n, factor K τ m) =
              (MvPolynomial.X 0 ^ f₀ τ * MvPolynomial.X 1 ^ f₁ τ) * C :=
          fun K f₀ f₁ hfm hltK τ hτ ↦ by
            rw [← Finset.mul_prod_erase Finset.univ (factor K τ) (Finset.mem_univ m₀), hfm τ]
            congr 1; refine Finset.prod_congr rfl fun m hm ↦ ?_
            have hne := (Finset.mem_erase.mp hm).1
            have hocc := locOccAt_eq_of_mem_blockFiber (S := S) hB0 hB1 hτ hne
            simp only [factor, hltK m hne, R, hocc.1, hocc.2]
        rw [Finset.sum_congr rfl (hprod (M + 1) (fun τ ↦ locOcc132At R τ m₀)
            (fun τ ↦ locOcc123At R τ m₀) (fun τ ↦ by dsimp only [factor, m₀]; simp)
            (fun m hne ↦ by have : m.val ≠ M := fun h ↦ hne (Fin.ext h); omega)),
          Finset.sum_congr rfl (hprod M (fun τ ↦ locOcc123At R τ m₀)
            (fun τ ↦ locOcc132At R τ m₀) (fun τ ↦ by dsimp only [factor, m₀]; simp)
            (fun _ _ ↦ Iff.rfl)), ← Finset.sum_mul, ← Finset.sum_mul]
        congr 1
        have hreassem : ∀ (a b : Equiv.Perm (Fin n) → ℕ)
            (a' b' : Equiv.Perm (Fin (blockA π₀ m₀).card) → ℕ),
            (∀ σ, a (reassembleBlock π₀ m₀ σ) = a' σ ∧ b (reassembleBlock π₀ m₀ σ) = b' σ) →
            (∑ τ ∈ blockFiber π₀ m₀,
              (MvPolynomial.X 0 ^ a τ * MvPolynomial.X 1 ^ b τ : MvPolynomial (Fin 2) ℕ)) =
            ∑ σ : Equiv.Perm (Fin (blockA π₀ m₀).card),
              (MvPolynomial.X 0 ^ a' σ * MvPolynomial.X 1 ^ b' σ : MvPolynomial (Fin 2) ℕ) :=
          fun a b a' b' hab ↦ (Finset.sum_bij (fun σ _ ↦ reassembleBlock π₀ m₀ σ)
            (fun σ _ ↦ reassembleBlock_mem_blockFiber π₀ m₀ σ)
            (fun _ _ _ _ h ↦ reassembleBlock_injective π₀ m₀ h)
            (fun τ hτ ↦ let ⟨σ, hσ⟩ := exists_reassembleBlock_of_mem_blockFiber hτ
              ⟨σ, Finset.mem_univ _, hσ⟩) (fun σ _ ↦ by rw [(hab σ).1, (hab σ).2])).symm
        rw [hreassem _ _ _ _ (fun σ ↦ ⟨(locOccAt_reassembleBlock hB0 hB1 hm₀ σ).2,
              (locOccAt_reassembleBlock hB0 hB1 hm₀ σ).1⟩),
          hreassem _ _ _ _ (fun σ ↦ locOccAt_reassembleBlock hB0 hB1 hm₀ σ)]
        exact (poly_symm_of_card_symm _ _ (hsym n π₀ m₀ hm₀)).symm
      · refine Finset.sum_congr rfl fun π hπ ↦ Finset.prod_congr rfl fun m _ ↦ ?_
        have hz := locOccAt_eq_zero_of_not_ltrMin (S := S) hB0 hB1 (Finset.mem_filter.mp hπ).2
        by_cases hm : m = m₀
        · rw [hm]; simp only [factor, R, hz.1, hz.2, pow_zero, mul_one, ite_self]
        · have : m.val ≠ M := fun h ↦ hm (Fin.ext h)
          simp only [factor, show (m.val < M + 1) ↔ (m.val < M) by omega]
  have hpoly : jointDistPoly n (pat132 R) (pat123 R) = jointDistPoly n (pat123 R) (pat132 R) := by
    have h0 : hybPoly 0 = jointDistPoly n (pat123 R) (pat132 R) := by
      rw [jointDistPoly_def]; refine Finset.sum_congr rfl fun π _ ↦ ?_
      simp_rw [show ∀ m, factor 0 π m = MvPolynomial.X 0 ^ locOcc123At R π m *
        MvPolynomial.X 1 ^ locOcc132At R π m from fun _ ↦ by dsimp only [factor]; simp]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        (sum_locOccAt R π).1, (sum_locOccAt R π).2]
    have hn : hybPoly n = jointDistPoly n (pat132 R) (pat123 R) := by
      rw [jointDistPoly_def]; refine Finset.sum_congr rfl fun π _ ↦ ?_
      simp_rw [show ∀ m, factor n π m = MvPolynomial.X 0 ^ locOcc132At R π m *
        MvPolynomial.X 1 ^ locOcc123At R π m from fun m ↦ by dsimp only [factor]; simp [m.isLt]]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        (sum_locOccAt R π).1, (sum_locOccAt R π).2]
    rw [← hn, ← h0]; exact hstep n le_rfl
  have hc := congrArg
    (fun P : MvPolynomial (Fin 2) ℕ ↦ P.coeff (Finsupp.single (0 : Fin 2) ℓ + Finsupp.single 1 k))
    hpoly
  rwa [coeff_jointDistPoly, coeff_jointDistPoly, jointMeshCount_swap] at hc

private lemma pairOcc_revPerm_mul {k : ℕ} (P : Fin k → Fin k → Prop) [∀ a b, Decidable (P a b)]
    {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) (σ : Equiv.Perm (Fin k)) :
    pairOcc12 P S ((Fin.revPerm : Equiv.Perm (Fin k)) * σ) = pairOcc21 P (horizFlip2 S) σ ∧
      pairOcc21 P S ((Fin.revPerm : Equiv.Perm (Fin k)) * σ) = pairOcc12 P (horizFlip2 S) σ := by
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
    rw [boxCoord_def, boxCoord_def, show #{s ∈ ({a, b} : Finset (Fin k)) | σ' s < σ' t} =
      2 - #{s ∈ ({a, b} : Finset (Fin k)) | σ s < σ t} by omega]
    change _ ↔ _ ∈ S.image (fun b ↦ (b.1, 2 - b.2))
    simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
    refine ⟨fun hmem ↦ ⟨_, _, hmem, rfl, by dsimp at hy2; omega⟩, fun ⟨x, y, hxy, hx, hy⟩ ↦ ?_⟩
    have hcy := (hS (x, y) hxy).2; convert hxy using 2; exacts [hx.symm, by omega]
  constructor <;> [simp only [pairOcc12, pairOcc21]; simp only [pairOcc21, pairOcc12]] <;>
    congr 1 <;> ext ⟨a, b⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOcc12_def, isOcc21_def] <;>
    refine and_congr_left fun _ ↦ and_congr_right fun hab ↦ ?_
  · change ((σ a).rev < (σ b).rev ∧ _) ↔ _; rw [Fin.rev_lt_rev]
    exact and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun hta ↦
      imp_congr_right fun htb ↦ not_congr (hbox hab hta htb)
  · change ((σ b).rev < (σ a).rev ∧ _) ↔ _; rw [Fin.rev_lt_rev]
    exact and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun hta ↦
      imp_congr_right fun htb ↦ not_congr (hbox hab hta htb)

/-! ### Part 1: Pairs `X^(2)_{11}` and `X^(2)_{12}` (Theorems 3.3 and 3.4) -/

/-- Explicit witness refuting the single-occurrence-per-block assertion in the proofs of
Theorems 3.3 and 3.4 (`arXiv:2506.23148`, lines 843 and 850): `3124 ∈ S₄` contains `2` occurrences
of `(12, innerX2 11)`, and `14235 ∈ S₅` has `2` occurrences of `(123, shadingX2 11)` inside the
single block `A₀`. -/
theorem innerX2_eleven_block_multi_occ_witness :
    let σ : Equiv.Perm (Fin 4) :=
      (PatternPerm.ofList [3, 1, 2, 4] (by decide) (by decide) (by decide)).perm
    let π : Equiv.Perm (Fin 5) :=
      (PatternPerm.ofList [1, 4, 2, 3, 5] (by decide) (by decide) (by decide)).perm
    σ.meshCount (pat12 (innerX2 11)) = 2 ∧
      occ123At (shadingX2 11) π 0 = 2 ∧
      π.meshCount (pat123 (shadingX2 11)) = 2 := by
  let π : Equiv.Perm (Fin 5) :=
    (PatternPerm.ofList [1, 4, 2, 3, 5] (by decide) (by decide) (by decide)).perm
  have htot : π.meshCount (pat123 (shadingX2 11)) = 2 := by decide
  have hsum := sum_occ123At (shadingX2 11) π
  have hz : ∀ m : Fin 5, m ≠ 0 → occ123At (shadingX2 11) π m = 0 := fun m hm ↦
    occ123At_eq_zero_of_not_ltrMin (B := baseX2) (S := innerX2 11) (by decide) Finset.Subset.rfl
      (fun hmin ↦ absurd (hmin 0 (Fin.pos_iff_ne_zero.mpr hm))
        (by fin_cases m <;> first | exact absurd rfl hm | decide))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 5)),
    Finset.sum_eq_zero (fun m hm ↦ hz m (Finset.mem_erase.mp hm).1), add_zero, htot] at hsum
  exact ⟨by decide, hsum, htot⟩

private lemma card_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q (e x)) :
    #{x : α | P x} = #{y : β | Q y} :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h' ↦ e.injective h') fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h (e.symm y)).mpr
        (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)⟩,
      e.apply_symm_apply y⟩

private lemma noIntruder_innerX2_eleven_iff {k : ℕ} {σ : Equiv.Perm (Fin k)} {a b : Fin k}
    (hab : a < b) :
    (∀ t : Fin k, t ≠ a → t ≠ b → boxCoord {a, b} σ t ∉ innerX2 11) ↔
      (max (σ a) (σ b)).val = (min (σ a) (σ b)).val + 1 ∧
        ∀ t : Fin k, σ t < min (σ a) (σ b) → a < t ∧ t < b := by
  have hmn_lt_mx : min (σ a) (σ b) < max (σ a) (σ b) := by
    rcases lt_or_gt_of_ne (fun h : σ a = σ b ↦ ne_of_lt hab (σ.injective h)) with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  constructor
  · intro hno; refine ⟨?_, fun t hlt ↦ ?_⟩
    · by_contra hne_consec
      have hmid : (min (σ a) (σ b)).val + 1 < (max (σ a) (σ b)).val := by
        have : (min (σ a) (σ b)).val < (max (σ a) (σ b)).val := hmn_lt_mx; omega
      let y : Fin k := ⟨(min (σ a) (σ b)).val + 1, hmid.trans (max (σ a) (σ b)).isLt⟩
      let t : Fin k := σ.symm y; have hσt : σ t = y := σ.apply_symm_apply y
      have hgt_mn : min (σ a) (σ b) < σ t := by rw [hσt, Fin.lt_def]; dsimp [y]; omega
      have hlt_mx : σ t < max (σ a) (σ b) := by rw [hσt, Fin.lt_def]; exact hmid
      apply hno t
        (fun h ↦ (le_total (σ a) (σ b)).elim
          (fun hab' ↦ absurd (h ▸ hgt_mn) (by simp [min_eq_left hab']))
          (fun hba' ↦ absurd (h ▸ hlt_mx) (by simp [max_eq_left hba'])))
        (fun h ↦ (le_total (σ a) (σ b)).elim
          (fun hab' ↦ absurd (h ▸ hlt_mx) (by simp [max_eq_right hab']))
          (fun hba' ↦ absurd (h ▸ hgt_mn) (by simp [min_eq_right hba'])))
      rw [boxCoord_pair σ hab]
      simp only [not_le_of_gt hgt_mn, hlt_mx.le, ↓reduceIte]; split_ifs <;> decide
    · have hta : t ≠ a := fun h ↦ not_lt_of_ge (min_le_left _ _) (h ▸ hlt)
      have htb : t ≠ b := fun h ↦ not_lt_of_ge (min_le_right _ _) (h ▸ hlt)
      have hbc := hno t hta htb
      rw [boxCoord_pair σ hab] at hbc; simp only [hlt.le, ↓reduceIte] at hbc
      have hat : a < t := by
        by_contra hle; exact hbc (by simp only [not_lt.mp hle, ↓reduceIte]; decide)
      exact ⟨hat, lt_of_le_of_ne
        (by by_contra hgt; exact hbc (by simp only [not_le_of_gt hat, hgt, ↓reduceIte]; decide))
        htb⟩
  · rintro ⟨hconsec, hbetween⟩ t hta htb; rw [boxCoord_pair σ hab]
    by_cases h1 : σ t ≤ min (σ a) (σ b)
    · have hlt : σ t < min (σ a) (σ b) := lt_of_le_of_ne h1 fun heq ↦
        (min_choice (σ a) (σ b)).elim (fun hm ↦ hta (σ.injective (heq.trans hm)))
          (fun hm ↦ htb (σ.injective (heq.trans hm)))
      obtain ⟨hat, htb_lt⟩ := hbetween t hlt
      simp only [h1, not_le_of_gt hat, htb_lt.le, ↓reduceIte]; decide
    · have h2 : ¬ (σ t ≤ max (σ a) (σ b)) := fun hle ↦ by
        have _hgt_val : (min (σ a) (σ b)).val < (σ t).val := not_le.mp h1
        have _hle_val : (σ t).val ≤ (max (σ a) (σ b)).val := hle
        have heq : σ t = max (σ a) (σ b) := Fin.ext (by omega)
        exact (max_choice (σ a) (σ b)).elim (fun hm ↦ hta (σ.injective (heq.trans hm)))
          (fun hm ↦ htb (σ.injective (heq.trans hm)))
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> decide

private def invRevEquiv (k : ℕ) : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun σ := σ.symm * Fin.revPerm
  invFun τ := Fin.revPerm * τ.symm
  left_inv σ := Equiv.ext fun x ↦ by
    change ((σ.symm * Fin.revPerm).symm x).rev = σ x
    rw [Fin.rev_eq_iff, Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
  right_inv τ := Equiv.ext fun x ↦ by
    change (Fin.revPerm * τ.symm).symm x.rev = τ x
    rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]

private lemma invRevEquiv_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Fin k) :
    invRevEquiv k σ u = σ.symm u.rev := rfl

private lemma isAdjGood_invRevEquiv_iff {k : ℕ} (actL actR : Fin k → Bool)
    (σ : Equiv.Perm (Fin k)) (u : Fin k) (hu : u.val + 1 < k) :
    let τ := invRevEquiv k σ; let u' : Fin k := ⟨u.val + 1, hu⟩
    let a := min (τ u) (τ u'); let b := max (τ u) (τ u')
    IsAdjGood actL actR (fun _ ↦ ∅) τ u ↔
      (∀ t : Fin k, t ≠ a → t ≠ b → boxCoord {a, b} σ t ∉ innerX2 11) ∧
        actL a = true ∧ actR b = true := by
  intro τ u' a b
  have hστ : ∀ w : Fin k, σ (τ w) = w.rev := fun w ↦ σ.apply_symm_apply w.rev
  have hτ_rev : ∀ x : Fin k, τ (σ x).rev = x := fun x ↦ by
    dsimp [τ]; rw [invRevEquiv_apply, Fin.rev_rev, σ.symm_apply_apply]
  have hu_lt_u' : u < u' := Fin.lt_def.mpr (by dsimp [u']; omega)
  have hne_τ : τ u ≠ τ u' := fun h ↦ ne_of_lt hu_lt_u' (τ.injective h)
  have hab : a < b := by
    dsimp [a, b]; rcases lt_or_gt_of_ne hne_τ with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  have hmn_mx_σ : min (σ a) (σ b) = u'.rev ∧ max (σ a) (σ b) = u.rev := by
    have hlt_rev : u'.rev < u.rev := Fin.rev_lt_rev.mpr hu_lt_u'
    dsimp [a, b]; rcases lt_or_gt_of_ne hne_τ with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, hστ u, hστ u',
        min_eq_right hlt_rev.le, max_eq_left hlt_rev.le]; exact ⟨rfl, rfl⟩
    · rw [min_eq_right h.le, max_eq_left h.le, hστ u, hστ u',
        min_eq_left hlt_rev.le, max_eq_right hlt_rev.le]; exact ⟨rfl, rfl⟩
  have hconsec : (max (σ a) (σ b)).val = (min (σ a) (σ b)).val + 1 := by
    rw [hmn_mx_σ.1, hmn_mx_σ.2, Fin.val_rev, Fin.val_rev]; dsimp [u']; omega
  rw [isAdjGood_def, noIntruder_innerX2_eleven_iff hab]
  refine ⟨fun ⟨_, htail, hactL, hactR, _⟩ ↦ ⟨⟨hconsec, fun t ht ↦ ?_⟩, hactL, hactR⟩,
    fun ⟨⟨_, hbetween⟩, hactL, hactR⟩ ↦
      ⟨hu, fun w huw ↦ ?_, hactL, hactR, fun _ _ ↦ Finset.notMem_empty _⟩⟩
  · rw [hmn_mx_σ.1] at ht; let w : Fin k := (σ t).rev
    have hτw : τ w = t := hτ_rev t
    have hu'w : u' < w := by simpa [w, Fin.rev_rev] using Fin.rev_lt_rev.mpr ht
    have hbounds : a ≤ t ∧ t ≤ b := hτw ▸ htail w (hu_lt_u'.trans hu'w).le
    have hnea : a ≠ t := fun heq ↦ (min_choice (τ u) (τ u')).elim
      (fun hm ↦ ne_of_lt (hu_lt_u'.trans hu'w) (τ.injective (hm.symm.trans (heq.trans hτw.symm))))
      (fun hm ↦ ne_of_lt hu'w (τ.injective (hm.symm.trans (heq.trans hτw.symm))))
    have hneb : t ≠ b := fun heq ↦ (max_choice (τ u) (τ u')).elim
      (fun hm ↦ ne_of_gt (hu_lt_u'.trans hu'w) (τ.injective (hτw.trans (heq.trans hm))))
      (fun hm ↦ ne_of_gt hu'w (τ.injective (hτw.trans (heq.trans hm))))
    exact ⟨lt_of_le_of_ne hbounds.1 hnea, lt_of_le_of_ne hbounds.2 hneb⟩
  · change a ≤ τ w ∧ τ w ≤ b
    by_cases hw1 : w = u
    · rw [hw1]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · by_cases hw2 : w = u'
      · rw [hw2]; exact ⟨min_le_right _ _, le_max_right _ _⟩
      · have hu'w : u' < w := Fin.lt_def.mpr (by
          have : u.val ≤ w.val := huw; have : w.val ≠ u.val := fun h ↦ hw1 (Fin.ext h)
          have : w.val ≠ u.val + 1 := fun h ↦ hw2 (Fin.ext h); dsimp [u']; omega)
        have hσw : σ (τ w) < min (σ a) (σ b) := by
          rw [hστ w, hmn_mx_σ.1]; exact Fin.rev_lt_rev.mpr hu'w
        exact ⟨(hbetween (τ w) hσw).1.le, (hbetween (τ w) hσw).2.le⟩

private lemma pairOcc_innerX2_eleven_eq_adjCounts {k : ℕ} (actL actR : Fin k → Bool)
    (σ : Equiv.Perm (Fin k)) :
    let P := fun a b : Fin k ↦ actL a = true ∧ actR b = true
    pairOcc12 P (innerX2 11) σ = adj21Count actL actR (fun _ ↦ ∅) (invRevEquiv k σ) ∧
      pairOcc21 P (innerX2 11) σ = adj12Count actL actR (fun _ ↦ ∅) (invRevEquiv k σ) := by
  intro P; let τ := invRevEquiv k σ
  have hστ : ∀ u : Fin k, σ (τ u) = u.rev := fun u ↦ σ.apply_symm_apply u.rev
  have hτ_rev : ∀ x : Fin k, τ (σ x).rev = x := fun x ↦ by
    dsimp [τ]; rw [invRevEquiv_apply, Fin.rev_rev, σ.symm_apply_apply]
  constructor
  · rw [pairOcc12, adj21Count_def]; symm
    refine Finset.card_bij (fun u hu ↦ (τ ⟨u.val + 1, (Finset.mem_filter.mp hu).2.1.1⟩, τ u))
      (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ τ.injective (Prod.mk.inj h).2) (fun ⟨a, b⟩ hp ↦ ?_)
    · obtain ⟨hgood, hlt⟩ := (Finset.mem_filter.mp hu).2; let u' : Fin k := ⟨u.val + 1, hgood.1⟩
      obtain ⟨hno, hactL, hactR⟩ := (isAdjGood_invRevEquiv_iff actL actR σ u hgood.1).mp hgood
      simp only [min_eq_right hlt.le, max_eq_left hlt.le] at hno hactL hactR
      have hσ_lt : σ (τ u') < σ (τ u) := by
        rw [hστ u', hστ u]; exact Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by dsimp [u']; omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isOcc12_def _ _ _ _).mpr ⟨hlt, hσ_lt, hno⟩, hactL, hactR⟩
    · rcases (Finset.mem_filter.mp hp).2 with ⟨hocc, hactL, hactR⟩
      dsimp only [P] at hocc hactL hactR
      rcases (isOcc12_def _ _ _ _).mp hocc with ⟨hab, hσab, hno⟩
      obtain ⟨hconsec, _⟩ := (noIntruder_innerX2_eleven_iff hab).mp hno
      rw [max_eq_right hσab.le, min_eq_left hσab.le] at hconsec
      let u : Fin k := (σ b).rev
      have hu_lt : u.val + 1 < k := by rw [Fin.val_rev]; have := (σ a).isLt; omega
      let u' : Fin k := ⟨u.val + 1, hu_lt⟩
      have hu'_eq : u' = (σ a).rev := by ext; dsimp [u', u]; have := (σ b).isLt; omega
      have hτu : τ u = b := hτ_rev b; have hτu' : τ u' = a := hu'_eq ▸ hτ_rev a
      have hgood : IsAdjGood actL actR (fun _ ↦ ∅) τ u := by
        refine (isAdjGood_invRevEquiv_iff actL actR σ u hu_lt).mpr ?_
        have h1 : τ u = b := hτu; have h2 : τ u' = a := hτu'; dsimp only [τ, u'] at h1 h2
        simp only [h1, h2, min_eq_right hab.le, max_eq_left hab.le]; exact ⟨hno, hactL, hactR⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hgood, by change τ u' < τ u; rwa [hτu', hτu]⟩⟩, Prod.ext hτu' hτu⟩
  · rw [pairOcc21, adj12Count_def]; symm
    refine Finset.card_bij (fun u hu ↦ (τ u, τ ⟨u.val + 1, (Finset.mem_filter.mp hu).2.1.1⟩))
      (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ τ.injective (Prod.mk.inj h).1) (fun ⟨a, b⟩ hp ↦ ?_)
    · obtain ⟨hgood, hlt⟩ := (Finset.mem_filter.mp hu).2; let u' : Fin k := ⟨u.val + 1, hgood.1⟩
      obtain ⟨hno, hactL, hactR⟩ := (isAdjGood_invRevEquiv_iff actL actR σ u hgood.1).mp hgood
      simp only [min_eq_left hlt.le, max_eq_right hlt.le] at hno hactL hactR
      have hσ_lt : σ (τ u') < σ (τ u) := by
        rw [hστ u', hστ u]; exact Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by dsimp [u']; omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isOcc21_def _ _ _ _).mpr ⟨hlt, hσ_lt, hno⟩, hactL, hactR⟩
    · rcases (Finset.mem_filter.mp hp).2 with ⟨hocc, hactL, hactR⟩
      dsimp only [P] at hocc hactL hactR
      rcases (isOcc21_def _ _ _ _).mp hocc with ⟨hab, hσba, hno⟩
      obtain ⟨hconsec, _⟩ := (noIntruder_innerX2_eleven_iff hab).mp hno
      rw [max_eq_left hσba.le, min_eq_right hσba.le] at hconsec
      let u : Fin k := (σ a).rev
      have hu_lt : u.val + 1 < k := by rw [Fin.val_rev]; have := (σ b).isLt; omega
      let u' : Fin k := ⟨u.val + 1, hu_lt⟩
      have hu'_eq : u' = (σ b).rev := by ext; dsimp [u', u]; have := (σ a).isLt; omega
      have hτu : τ u = a := hτ_rev a; have hτu' : τ u' = b := hu'_eq ▸ hτ_rev b
      have hgood : IsAdjGood actL actR (fun _ ↦ ∅) τ u := by
        refine (isAdjGood_invRevEquiv_iff actL actR σ u hu_lt).mpr ?_
        have h1 : τ u = a := hτu; have h2 : τ u' = b := hτu'; dsimp only [τ, u'] at h1 h2
        simp only [h1, h2, min_eq_left hab.le, max_eq_right hab.le]; exact ⟨hno, hactL, hactR⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hgood, by change τ u < τ u'; rwa [hτu, hτu']⟩⟩, Prod.ext hτu hτu'⟩

private lemma pairOcc_innerX2_eleven_symm {k : ℕ} (actL actR : Fin k → Bool) (c₁ c₂ : ℕ) :
    let P := fun a b : Fin k ↦ actL a = true ∧ actR b = true
    #{σ : Equiv.Perm (Fin k) |
        pairOcc12 P (innerX2 11) σ = c₁ ∧ pairOcc21 P (innerX2 11) σ = c₂} =
      #{σ : Equiv.Perm (Fin k) |
        pairOcc12 P (innerX2 11) σ = c₂ ∧ pairOcc21 P (innerX2 11) σ = c₁} := by
  intro P
  have hbij : ∀ x y : ℕ,
      #{σ : Equiv.Perm (Fin k) |
          pairOcc12 P (innerX2 11) σ = x ∧ pairOcc21 P (innerX2 11) σ = y} =
        #{τ : Equiv.Perm (Fin k) |
          adj12Count actL actR (fun _ ↦ ∅) τ = y ∧ adj21Count actL actR (fun _ ↦ ∅) τ = x} :=
    fun x y ↦ card_filter_eq_of_equiv (invRevEquiv k) _ _ fun σ ↦ by
      obtain ⟨h1, h2⟩ := pairOcc_innerX2_eleven_eq_adjCounts actL actR σ
      rw [h1, h2, and_comm]
  rw [hbij c₁ c₂, hbij c₂ c₁]; exact adjCounts_symm actL actR (by simp) c₂ c₁

/-- Uniform joint equidistribution for `liftShading B (innerX2 11)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.3 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_eleven {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 11)) := by
  refine isJointlyEquidistributed_liftShading_of_pairOcc_symm hB0 hB1 fun n π m _ c₁ c₂ ↦ ?_
  let k := (blockA π m).card; let e := (blockA π m).orderEmbOfFin rfl
  let actL : Fin k → Bool := fun _ ↦ true
  let actR : Fin k → Bool :=
    fun b ↦ decide ((3, 0) ∈ B → ∀ t : Fin n, m < t → π t < π m → t < e b)
  let P : Fin k → Fin k → Prop := fun a b ↦ actL a = true ∧ actR b = true
  have hnot_row2 : ∀ x : ℕ, (x, 2) ∉ innerX2 11 := fun x hmem ↦ by
    have hx := (innerX2_le_two 11 (x, 2) hmem).1
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by dsimp at hx; omega) with rfl | rfl | rfl <;>
      exact absurd hmem (by decide)
  have hP : ∀ {a b : Fin k}, a < b → (OuterAllowed B (innerX2 11) π m a b ↔ P a b) :=
    fun {_ _} _ ↦ by
      rw [outerAllowed_def]; dsimp only [P, actL, actR, e]; simp only [true_and, decide_eq_true_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ ↦ hnot_row2 _⟩⟩
  simp_rw [(pairOcc_congr_lt hP).1, (pairOcc_congr_lt hP).2]
  exact pairOcc_innerX2_eleven_symm actL actR c₁ c₂

/-- Uniform joint equidistribution for `liftShading B (innerX2 12)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.4 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_twelve {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 12)) := by
  refine isJointlyEquidistributed_liftShading_of_pairOcc_symm hB0 hB1 fun n π m _ c₁ c₂ ↦ ?_
  let k := (blockA π m).card; let e := (blockA π m).orderEmbOfFin rfl
  let actL : Fin k → Bool :=
    fun a ↦ decide (∀ t : Fin n, m < t → (∃ s < m, π s ≤ π t) → e a < t)
  let actR : Fin k → Bool := fun b ↦
    decide (((3, 0) ∈ B → ∀ t : Fin n, m < t → π t < π m → t < e b) ∧
      (∀ t : Fin n, m < t → (∃ s < m, π s ≤ π t) → t ≤ e b))
  let P : Fin k → Fin k → Prop := fun a b ↦ actL a = true ∧ actR b = true
  have hP_lt : ∀ {a b : Fin k}, a < b → (OuterAllowed B (innerX2 12) π m a b ↔ P a b) :=
    fun {a b} hab ↦ by
      have heab : e a < e b := e.lt_iff_lt.mpr hab
      have hcard : ∀ t : Fin n,
          (#{w ∈ ({a, b} : Finset (Fin k)) | e w < t}, 2) ∉ innerX2 12 ↔ e a < t ∧ t ≤ e b :=
        fun t ↦ by
          rw [show #{w ∈ ({a, b} : Finset (Fin k)) | e w < t} =
              #{z ∈ ({e a, e b} : Finset (Fin n)) | z < t} by
              rw [← show ({a, b} : Finset (Fin k)).image e = {e a, e b} by simp,
                Finset.filter_image, Finset.card_image_of_injective _ e.injective],
            card_pair_lt heab]
          split_ifs with h1 h2
          · exact ⟨fun h ↦ absurd (by decide : (0, 2) ∈ innerX2 12) h,
              fun h ↦ absurd h.1 (not_lt_of_ge h1)⟩
          · exact ⟨fun _ ↦ ⟨not_le.mp h1, h2⟩, fun _ ↦ by decide⟩
          · exact ⟨fun h ↦ absurd (by decide : (2, 2) ∈ innerX2 12) h, fun h ↦ absurd h.2 h2⟩
      rw [outerAllowed_def]; dsimp only [P, actL, actR, e] at hcard ⊢
      simp only [hcard, decide_eq_true_eq]
      exact ⟨fun ⟨h30, hboth⟩ ↦
          ⟨fun t hmt hex ↦ (hboth t hmt hex).1, h30, fun t hmt hex ↦ (hboth t hmt hex).2⟩,
        fun ⟨hL, h30, hR⟩ ↦ ⟨h30, fun t hmt hex ↦ ⟨hL t hmt hex, hR t hmt hex⟩⟩⟩
  simp_rw [(pairOcc_congr_lt hP_lt).1, (pairOcc_congr_lt hP_lt).2]
  have hflip : horizFlip2 (innerX2 11) = innerX2 12 := by decide
  have hrev_bij : ∀ x y : ℕ,
      #{σ : Equiv.Perm (Fin k) |
          pairOcc12 P (innerX2 12) σ = x ∧ pairOcc21 P (innerX2 12) σ = y} =
        #{τ : Equiv.Perm (Fin k) |
          pairOcc12 P (innerX2 11) τ = y ∧ pairOcc21 P (innerX2 11) τ = x} :=
    fun x y ↦ Finset.card_bij (fun σ _ ↦ (Fin.revPerm : Equiv.Perm (Fin k)) * σ)
      (fun σ hσ ↦ by
        rw [Finset.mem_filter] at hσ ⊢
        obtain ⟨h1, h2⟩ := pairOcc_revPerm_mul P (innerX2_le_two 11) σ; rw [hflip] at h1 h2
        exact ⟨Finset.mem_univ _, h1.trans hσ.2.2, h2.trans hσ.2.1⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h) fun τ hτ ↦ by
        rw [Finset.mem_filter] at hτ; let σ := (Fin.revPerm : Equiv.Perm (Fin k)) * τ
        have hmul : (Fin.revPerm : Equiv.Perm (Fin k)) * σ = τ := by
          ext u; simp [σ, Equiv.Perm.mul_apply]
        obtain ⟨h1, h2⟩ := pairOcc_revPerm_mul P (innerX2_le_two 11) σ
        rw [hflip, hmul] at h1 h2
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h2.symm.trans hτ.2.2, h1.symm.trans hτ.2.1⟩, hmul⟩
  rw [hrev_bij c₁ c₂, hrev_bij c₂ c₁]; exact pairOcc_innerX2_eleven_symm actL actR c₂ c₁

/-! ### Part 2: Lemma 3.5 (`lem_box_X2`) and Pair `X^(2)_{13}` (Theorem 3.6) -/

private lemma noIntruder_innerX2_thirteen_iff {k : ℕ} {σ : Equiv.Perm (Fin k)} {a b : Fin k}
    (hab : a < b) :
    (∀ t : Fin k, t ≠ a → t ≠ b → boxCoord {a, b} σ t ∉ innerX2 13) ↔
      ∀ t : Fin k, t < b → t ≠ a → σ t < min (σ a) (σ b) := by
  refine ⟨fun hno t htb hta ↦ by_contra fun hge ↦ ?_, fun hlt t hta htb ↦ ?_⟩
  · have hnot_le : ¬ (σ t ≤ min (σ a) (σ b)) := fun hle ↦ hge (lt_of_le_of_ne hle fun heq ↦
      (min_choice (σ a) (σ b)).elim (fun hm ↦ hta (σ.injective (heq.trans hm)))
        (fun hm ↦ ne_of_lt htb (σ.injective (heq.trans hm))))
    apply hno t hta (ne_of_lt htb)
    rw [boxCoord_pair σ hab]; simp only [htb.le, hnot_le, ↓reduceIte]; split_ifs <;> decide
  · rw [boxCoord_pair σ hab]; by_cases h1 : t ≤ b
    · simp only [h1, (hlt t (lt_of_le_of_ne h1 htb) hta).le, ↓reduceIte]; split_ifs <;> decide
    · simp only [show ¬ (t ≤ a) from fun h ↦ h1 (h.trans hab.le), h1, ↓reduceIte]
      split_ifs <;> decide

private def snocPerm {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' (Fin.last m)).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' v).symm)

@[simp] private lemma snocPerm_last {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    snocPerm v τ (Fin.last m) = v := by simp [snocPerm]

@[simp] private lemma snocPerm_castSucc {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : snocPerm v τ j.castSucc = v.succAbove (τ j) := by
  dsimp [snocPerm]; rw [← Fin.succAbove_last, finSuccEquiv'_succAbove]; simp

private lemma snocPerm_bijective (m : ℕ) :
    Function.Bijective (fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦ snocPerm p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨v₁, τ₁⟩ ⟨v₂, τ₂⟩ h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have hv : v₁ = v₂ := by
    simpa using congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m)) h
  subst hv; refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
  have hj := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ j.castSucc) h
  simp only [snocPerm_castSucc] at hj; exact Fin.succAbove_right_injective hj

private noncomputable def snocEquiv (m : ℕ) :
    (Fin (m + 1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p ↦ snocPerm p.1 p.2) (snocPerm_bijective m)

@[simp] private lemma snocEquiv_apply {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    snocEquiv m (v, τ) = snocPerm v τ := rfl

private lemma isOcc_snocPerm_castSucc {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (a b : Fin m) :
    (IsOcc12 (innerX2 13) (snocPerm v τ) a.castSucc b.castSucc ↔ IsOcc12 (innerX2 13) τ a b) ∧
      (IsOcc21 (innerX2 13) (snocPerm v τ) a.castSucc b.castSucc ↔ IsOcc21 (innerX2 13) τ a b) := by
  have hmin : min (snocPerm v τ a.castSucc) (snocPerm v τ b.castSucc) =
      v.succAbove (min (τ a) (τ b)) := by
    rw [snocPerm_castSucc, snocPerm_castSucc]; exact v.succAboveOrderEmb.monotone.map_min.symm
  have hno_iff : a < b →
      ((∀ t : Fin (m + 1), t ≠ a.castSucc → t ≠ b.castSucc →
          boxCoord {a.castSucc, b.castSucc} (snocPerm v τ) t ∉ innerX2 13) ↔
        (∀ t' : Fin m, t' ≠ a → t' ≠ b → boxCoord {a, b} τ t' ∉ innerX2 13)) := fun hab ↦ by
    rw [noIntruder_innerX2_thirteen_iff (Fin.castSucc_lt_castSucc_iff.mpr hab),
      noIntruder_innerX2_thirteen_iff hab]
    exact ⟨fun h t' ht'b ht'a ↦ v.succAbove_lt_succAbove_iff.mp (by
        simpa [snocPerm_castSucc, hmin] using h t'.castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr ht'b)
          (fun heq ↦ ht'a (Fin.castSucc_injective _ heq))),
      fun h t htb hta ↦ by
        obtain ⟨t', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (htb.trans_le (Fin.le_last _)))
        rw [snocPerm_castSucc, hmin]
        exact v.succAbove_lt_succAbove_iff.mpr
          (h t' (Fin.castSucc_lt_castSucc_iff.mp htb) (fun heq ↦ hta (congrArg Fin.castSucc heq)))⟩
  constructor <;> [rw [isOcc12_def, isOcc12_def]; rw [isOcc21_def, isOcc21_def]] <;>
    rw [Fin.castSucc_lt_castSucc_iff, snocPerm_castSucc, snocPerm_castSucc,
      v.succAbove_lt_succAbove_iff] <;>
    exact and_congr_right fun hab ↦ and_congr_right fun _ ↦ hno_iff hab

private lemma isOcc_snocPerm_last_iff {d : ℕ} (v : Fin (d + 2)) (τ : Equiv.Perm (Fin (d + 1))) :
    let σ := snocPerm v τ; let secondTop : Fin (d + 2) := ⟨d, by omega⟩
    (∀ a : Fin (d + 2), IsOcc12 (innerX2 13) σ a (Fin.last (d + 1)) ↔
        v = Fin.last (d + 1) ∧ a = σ.symm secondTop) ∧
      (∀ a : Fin (d + 2), IsOcc21 (innerX2 13) σ a (Fin.last (d + 1)) ↔
        v = secondTop ∧ a = σ.symm (Fin.last (d + 1))) := by
  intro σ secondTop
  have hσL : σ (Fin.last (d + 1)) = v := snocPerm_last v τ
  have hval_L : (Fin.last (d + 1)).val = d + 1 := Fin.val_last (d + 1)
  have hval_S : secondTop.val = d := rfl
  have htop_two : ∀ {a : Fin (d + 2)}, a < Fin.last (d + 1) →
      (∀ t < Fin.last (d + 1), t ≠ a → σ t < min (σ a) v) → secondTop ≤ min (σ a) v :=
    fun {a} _ hlt ↦ by_contra fun hnot ↦ by
      let y : Fin (d + 2) :=
        if max (σ a) v = Fin.last (d + 1) then secondTop else Fin.last (d + 1)
      have hy_ge : secondTop ≤ y := by dsimp [y]; split_ifs <;> [exact le_rfl; exact Fin.le_last _]
      have hy_gt_min : min (σ a) v < y := (not_le.mp hnot).trans_le hy_ge
      have hy_ne_max : y ≠ max (σ a) v := by
        dsimp [y]; split_ifs with hmx
        · rw [hmx]; intro h; have := congrArg Fin.val h; omega
        · exact Ne.symm hmx
      have hy_ne_a : y ≠ σ a := fun h ↦ (le_total (σ a) v).elim
        (fun hle ↦ ne_of_gt (min_eq_left hle ▸ hy_gt_min) h)
        (fun hge ↦ hy_ne_max (h.trans (max_eq_left hge).symm))
      have hy_ne_v : y ≠ v := fun h ↦ (le_total (σ a) v).elim
        (fun hle ↦ hy_ne_max (h.trans (max_eq_right hle).symm))
        (fun hge ↦ ne_of_gt (min_eq_right hge ▸ hy_gt_min) h)
      let t := σ.symm y
      have htL : t < Fin.last (d + 1) := lt_of_le_of_ne (Fin.le_last t) fun heq ↦
        hy_ne_v ((σ.apply_symm_apply y).symm.trans (congrArg σ heq |>.trans hσL))
      have hbad := hlt t htL
        (fun heq ↦ hy_ne_a ((σ.apply_symm_apply y).symm.trans (congrArg σ heq)))
      exact not_lt_of_ge hy_gt_min.le (σ.apply_symm_apply y ▸ hbad)
  constructor <;> intro a <;> [rw [isOcc12_def]; rw [isOcc21_def]]
  · refine ⟨fun ⟨haL, hσav, hno⟩ ↦ ?_, fun ⟨hv_eq, ha_eq⟩ ↦ ?_⟩
    · have hge := htop_two haL (hσL ▸ (noIntruder_innerX2_thirteen_iff haL).mp hno)
      rw [hσL] at hσav; rw [min_eq_left hσav.le] at hge
      have : d ≤ (σ a).val := hge; have : (σ a).val < v.val := hσav; have := v.isLt
      have hsa : σ a = secondTop := Fin.ext (by omega)
      exact ⟨Fin.ext (by omega), by rw [← hsa, σ.symm_apply_apply]⟩
    · rw [ha_eq]; have hσa : σ (σ.symm secondTop) = secondTop := σ.apply_symm_apply _
      have hσL' : σ (Fin.last (d + 1)) = Fin.last (d + 1) := hσL.trans hv_eq
      have haL : σ.symm secondTop < Fin.last (d + 1) := lt_of_le_of_ne (Fin.le_last _) fun heq ↦ by
        have := congrArg Fin.val (hσa.symm.trans (congrArg σ heq |>.trans hσL')); omega
      have hσ_lt : σ (σ.symm secondTop) < σ (Fin.last (d + 1)) := by
        rw [hσa, hσL', Fin.lt_def]; omega
      refine ⟨haL, hσ_lt, (noIntruder_innerX2_thirteen_iff haL).mpr fun t htL hta ↦ ?_⟩
      rw [min_eq_left hσ_lt.le, hσa]
      have : (σ t).val ≠ d + 1 := fun h ↦
        ne_of_lt htL (σ.injective ((Fin.ext (h.trans hval_L.symm)).trans hσL'.symm))
      have : (σ t).val ≠ d := fun h ↦
        hta (σ.injective ((Fin.ext (h.trans hval_S.symm)).trans hσa.symm))
      exact Fin.lt_def.mpr (by have := (σ t).isLt; omega)
  · refine ⟨fun ⟨haL, hvσa, hno⟩ ↦ ?_, fun ⟨hv_eq, ha_eq⟩ ↦ ?_⟩
    · have hge := htop_two haL (hσL ▸ (noIntruder_innerX2_thirteen_iff haL).mp hno)
      rw [hσL] at hvσa; rw [min_eq_right hvσa.le] at hge
      have : d ≤ v.val := hge; have : v.val < (σ a).val := hvσa; have := (σ a).isLt
      have hsa : σ a = Fin.last (d + 1) := Fin.ext (by omega)
      exact ⟨Fin.ext (by omega), by rw [← hsa, σ.symm_apply_apply]⟩
    · rw [ha_eq]
      have hσa : σ (σ.symm (Fin.last (d + 1))) = Fin.last (d + 1) := σ.apply_symm_apply _
      have hσL' : σ (Fin.last (d + 1)) = secondTop := hσL.trans hv_eq
      have haL : σ.symm (Fin.last (d + 1)) < Fin.last (d + 1) :=
        lt_of_le_of_ne (Fin.le_last _) fun heq ↦ by
          have := congrArg Fin.val (hσa.symm.trans (congrArg σ heq |>.trans hσL')); omega
      have hσ_lt : σ (Fin.last (d + 1)) < σ (σ.symm (Fin.last (d + 1))) := by
        rw [hσa, hσL', Fin.lt_def]; omega
      refine ⟨haL, hσ_lt, (noIntruder_innerX2_thirteen_iff haL).mpr fun t htL hta ↦ ?_⟩
      rw [min_eq_right hσ_lt.le, hσL']
      have : (σ t).val ≠ d := fun h ↦
        ne_of_lt htL (σ.injective ((Fin.ext (h.trans hval_S.symm)).trans hσL'.symm))
      have : (σ t).val ≠ d + 1 := fun h ↦
        hta (σ.injective ((Fin.ext (h.trans hval_L.symm)).trans hσa.symm))
      exact Fin.lt_def.mpr (by have := (σ t).isLt; omega)

private lemma pairOcc_snocPerm {d : ℕ} (Q : Fin (d + 2) → Bool)
    (v : Fin (d + 2)) (τ : Equiv.Perm (Fin (d + 1))) :
    pairOcc12 (fun _ b ↦ Q b = true) (innerX2 13) (snocPerm v τ) =
        pairOcc12 (fun _ b' ↦ Q b'.castSucc = true) (innerX2 13) τ +
          (if Q (Fin.last (d + 1)) = true ∧ v = Fin.last (d + 1) then 1 else 0) ∧
      pairOcc21 (fun _ b ↦ Q b = true) (innerX2 13) (snocPerm v τ) =
        pairOcc21 (fun _ b' ↦ Q b'.castSucc = true) (innerX2 13) τ +
          (if Q (Fin.last (d + 1)) = true ∧ v = (⟨d, by omega⟩ : Fin (d + 2)) then 1 else 0) := by
  let secondTop : Fin (d + 2) := ⟨d, by omega⟩; let σ := snocPerm v τ
  have hsplit : ∀ (Occ : Equiv.Perm (Fin (d + 2)) → Fin (d + 2) → Fin (d + 2) → Prop)
      [∀ x a b, Decidable (Occ x a b)]
      (Occ' : Equiv.Perm (Fin (d + 1)) → Fin (d + 1) → Fin (d + 1) → Prop)
      [∀ x a b, Decidable (Occ' x a b)] (vTarget aTarget : Fin (d + 2)),
      (∀ a b, Occ σ a b → a < b) →
      (∀ a b : Fin (d + 1), Occ σ a.castSucc b.castSucc ↔ Occ' τ a b) →
      (∀ a : Fin (d + 2), Occ σ a (Fin.last (d + 1)) ↔ v = vTarget ∧ a = aTarget) →
      #{p : Fin (d + 2) × Fin (d + 2) | Occ σ p.1 p.2 ∧ Q p.2 = true} =
        #{p : Fin (d + 1) × Fin (d + 1) | Occ' τ p.1 p.2 ∧ Q p.2.castSucc = true} +
          (if Q (Fin.last (d + 1)) = true ∧ v = vTarget then 1 else 0) := by
    intro Occ _ Occ' _ vTarget aTarget hlt hcast hlast
    let S := Finset.univ.filter (fun p : Fin (d + 2) × Fin (d + 2) ↦ Occ σ p.1 p.2 ∧ Q p.2 = true)
    have hpart : #S = #{p ∈ S | p.2 ≠ Fin.last (d + 1)} + #{p ∈ S | p.2 = Fin.last (d + 1)} := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.2 = Fin.last (d + 1))
      change #{p ∈ S | p.2 = Fin.last (d + 1)} + #{p ∈ S | p.2 ≠ Fin.last (d + 1)} = #S at h; omega
    have hpre : #{p ∈ S | p.2 ≠ Fin.last (d + 1)} =
        #{p : Fin (d + 1) × Fin (d + 1) | Occ' τ p.1 p.2 ∧ Q p.2.castSucc = true} :=
      (Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc))
        (fun ⟨a, b⟩ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hcast a b).mpr (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2⟩,
          ne_of_lt (Fin.castSucc_lt_last b)⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1)
          (Fin.castSucc_injective _ (Prod.mk.inj h).2))
        (fun ⟨a, b⟩ hp ↦ by
          obtain ⟨b', rfl⟩ := Fin.eq_castSucc_of_ne_last (Finset.mem_filter.mp hp).2
          have hocc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last
            (ne_of_lt ((hlt a b'.castSucc hocc.1).trans (Fin.castSucc_lt_last b')))
          exact ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hcast a' b').mp hocc.1, hocc.2⟩, rfl⟩)).symm
    have htop : #{p ∈ S | p.2 = Fin.last (d + 1)} =
        if Q (Fin.last (d + 1)) = true ∧ v = vTarget then 1 else 0 := by
      split_ifs with h
      · rw [show S.filter (fun p ↦ p.2 = Fin.last (d + 1)) = {(aTarget, Fin.last (d + 1))} by
          ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hocc, _⟩, hb⟩ ↦ by subst hb; exact ⟨((hlast a).mp hocc).2, rfl⟩,
            fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; exact ⟨⟨(hlast _).mpr ⟨h.2, rfl⟩, h.1⟩, rfl⟩⟩,
          Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro ⟨a, b⟩ hp rfl
        exact h ⟨(Finset.mem_filter.mp hp).2.2, ((hlast a).mp (Finset.mem_filter.mp hp).2.1).1⟩
    change #S = _; rw [hpart, hpre, htop]
  obtain ⟨hlast12, hlast21⟩ := isOcc_snocPerm_last_iff v τ
  exact ⟨hsplit (IsOcc12 (innerX2 13)) (IsOcc12 (innerX2 13)) (Fin.last (d + 1))
      (σ.symm secondTop) (fun _ _ h ↦ ((isOcc12_def _ _ _ _).mp h).1)
      (fun a b ↦ (isOcc_snocPerm_castSucc v τ a b).1) hlast12,
    hsplit (IsOcc21 (innerX2 13)) (IsOcc21 (innerX2 13)) secondTop
      (σ.symm (Fin.last (d + 1))) (fun _ _ h ↦ ((isOcc21_def _ _ _ _).mp h).1)
      (fun a b ↦ (isOcc_snocPerm_castSucc v τ a b).2) hlast21⟩

private noncomputable def boxInvol : ∀ {k : ℕ}, Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | d + 2 => (snocEquiv (d + 1)).symm.trans
      (((Equiv.swap (Fin.last (d + 1)) ⟨d, by omega⟩).prodCongr (@boxInvol (d + 1))).trans
        (snocEquiv (d + 1)))

private lemma boxInvol_snocPerm {d : ℕ} (v : Fin (d + 2)) (τ : Equiv.Perm (Fin (d + 1))) :
    boxInvol (snocPerm v τ) =
      snocPerm (Equiv.swap (Fin.last (d + 1)) ⟨d, by omega⟩ v) (boxInvol τ) := by
  change snocEquiv (d + 1) (((Equiv.swap (Fin.last (d + 1)) ⟨d, by omega⟩).prodCongr boxInvol)
    ((snocEquiv (d + 1)).symm (snocEquiv (d + 1) (v, τ)))) = _
  rw [(snocEquiv (d + 1)).symm_apply_apply]; rfl

private lemma pairOcc_innerX2_thirteen_boxInvol {k : ℕ} (Q : Fin k → Bool)
    (σ : Equiv.Perm (Fin k)) :
    pairOcc12 (fun _ b ↦ Q b = true) (innerX2 13) (boxInvol σ) =
        pairOcc21 (fun _ b ↦ Q b = true) (innerX2 13) σ ∧
      pairOcc21 (fun _ b ↦ Q b = true) (innerX2 13) (boxInvol σ) =
        pairOcc12 (fun _ b ↦ Q b = true) (innerX2 13) σ := by
  induction k with
  | zero => simp [pairOcc12, pairOcc21]
  | succ m ih =>
    cases m with
    | zero =>
      have h0 : ∀ ω : Equiv.Perm (Fin 1),
          pairOcc12 (fun _ b ↦ Q b = true) (innerX2 13) ω = 0 ∧
            pairOcc21 (fun _ b ↦ Q b = true) (innerX2 13) ω = 0 := fun ω ↦ by
        constructor <;> [rw [pairOcc12]; rw [pairOcc21]] <;>
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] <;> rintro ⟨a, b⟩ _ ⟨hocc, _⟩
        · exact absurd ((isOcc12_def _ _ _ _).mp hocc).1 (by omega)
        · exact absurd ((isOcc21_def _ _ _ _).mp hocc).1 (by omega)
      rw [(h0 (boxInvol σ)).1, (h0 (boxInvol σ)).2, (h0 σ).1, (h0 σ).2]; exact ⟨rfl, rfl⟩
    | succ d =>
      obtain ⟨⟨v, τ⟩, rfl⟩ := (snocPerm_bijective (d + 1)).2 σ; rw [boxInvol_snocPerm]
      let secondTop : Fin (d + 2) := ⟨d, by omega⟩
      obtain ⟨h12_l, h21_l⟩ :=
        pairOcc_snocPerm Q (Equiv.swap (Fin.last (d + 1)) secondTop v) (boxInvol τ)
      obtain ⟨h12_r, h21_r⟩ := pairOcc_snocPerm Q v τ
      obtain ⟨ih12, ih21⟩ := ih (fun b' ↦ Q b'.castSucc) τ
      have hsw1 : (Equiv.swap (Fin.last (d + 1)) secondTop v = Fin.last (d + 1)) ↔ v = secondTop :=
        ⟨fun h ↦ by
            simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using
              congrArg (Equiv.swap (Fin.last (d + 1)) secondTop) h,
          fun h ↦ h ▸ Equiv.swap_apply_right _ _⟩
      have hsw2 : (Equiv.swap (Fin.last (d + 1)) secondTop v = secondTop) ↔ v = Fin.last (d + 1) :=
        ⟨fun h ↦ by
            simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using
              congrArg (Equiv.swap (Fin.last (d + 1)) secondTop) h,
          fun h ↦ h ▸ Equiv.swap_apply_left _ _⟩
      rw [h12_l, h21_l, h12_r, h21_r, ih12, ih21]
      exact ⟨congrArg _ (if_congr (and_congr_right fun _ ↦ hsw1) rfl rfl),
        congrArg _ (if_congr (and_congr_right fun _ ↦ hsw2) rfl rfl)⟩

/-- **Lemma 3.5 (`lem-box-X_2`)**: `(12, {(0,1), (0,2), (1,1), (1,2)})` and
`(21, {(0,1), (0,2), (1,1), (1,2)})` are jointly equidistributed. -/
theorem lem_box_X2 : IsJointlyEquidistributed12And21 (innerX2 13) := by
  rw [isJointlyEquidistributed12And21_iff]
  have h12 : ∀ {n : ℕ} (τ : Equiv.Perm (Fin n)), τ.meshCount (pat12 (innerX2 13)) =
      pairOcc12 (fun _ _ ↦ (true : Bool) = true) (innerX2 13) τ := fun τ ↦ by
    rw [meshOccCount_pat12_eq_card, pairOcc12]; congr 1; ext p; simp
  have h21 : ∀ {n : ℕ} (τ : Equiv.Perm (Fin n)), τ.meshCount (pat21 (innerX2 13)) =
      pairOcc21 (fun _ _ ↦ (true : Bool) = true) (innerX2 13) τ := fun τ ↦ by
    rw [meshOccCount_pat21_eq_card, pairOcc21]; congr 1; ext p; simp
  refine isJointEquidistributed_of_equiv (fun n ↦ boxInvol (k := n))
    (fun n ω ↦ by rw [h21, h12]; exact (pairOcc_innerX2_thirteen_boxInvol (fun _ ↦ true) ω).2)
    (fun n ω ↦ by rw [h12, h21]; exact (pairOcc_innerX2_thirteen_boxInvol (fun _ ↦ true) ω).1)

/-- Uniform joint equidistribution for `liftShading B (innerX2 13)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.6 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_thirteen {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 13)) := by
  refine isJointlyEquidistributed_liftShading_of_pairOcc_symm hB0 hB1 fun n π m _ c₁ c₂ ↦ ?_
  let k := (blockA π m).card; let e := (blockA π m).orderEmbOfFin rfl
  let Q : Fin k → Bool := fun b ↦
    decide (((3, 0) ∈ B → ∀ t : Fin n, m < t → π t < π m → t < e b) ∧
      (∀ t : Fin n, m < t → (∃ s < m, π s ≤ π t) → e b < t))
  have hQ_lt : ∀ {a b : Fin k}, a < b → (OuterAllowed B (innerX2 13) π m a b ↔ Q b = true) :=
    fun {a b} hab ↦ by
      have heab : e a < e b := e.lt_iff_lt.mpr hab
      have hcard : ∀ t : Fin n,
          (#{w ∈ ({a, b} : Finset (Fin k)) | e w < t}, 2) ∉ innerX2 13 ↔ e b < t := fun t ↦ by
        rw [show #{w ∈ ({a, b} : Finset (Fin k)) | e w < t} =
            #{z ∈ ({e a, e b} : Finset (Fin n)) | z < t} by
            rw [← show ({a, b} : Finset (Fin k)).image e = {e a, e b} by simp,
              Finset.filter_image, Finset.card_image_of_injective _ e.injective],
          card_pair_lt heab]
        split_ifs with h1 h2
        · exact ⟨fun h ↦ absurd (by decide : (0, 2) ∈ innerX2 13) h,
            fun h ↦ absurd h (not_lt_of_ge (h1.trans heab.le))⟩
        · exact ⟨fun h ↦ absurd (by decide : (1, 2) ∈ innerX2 13) h,
            fun h ↦ absurd h (not_lt_of_ge h2)⟩
        · exact ⟨fun _ ↦ not_le.mp h2, fun _ ↦ by decide⟩
      rw [outerAllowed_def]; dsimp only [Q, e] at hcard ⊢; simp only [hcard, decide_eq_true_eq]
  simp_rw [(pairOcc_congr_lt hQ_lt).1, (pairOcc_congr_lt hQ_lt).2]
  exact (card_filter_eq_of_equiv boxInvol _ _ fun σ ↦ by
    obtain ⟨h1, h2⟩ := pairOcc_innerX2_thirteen_boxInvol Q σ; rw [h1, h2, and_comm]).symm

end Papers.arxiv_2506_23148
