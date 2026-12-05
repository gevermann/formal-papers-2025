module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12161.Defs

/-!
# The Automorphisms $\widetilde{h}^{[\ell]}$ and Branch Subgroups $\Gamma_{\ell}$

Constructs the recursive homomorphism `tildeAut N ℓ : HGroup G →* SeqTreeAut _`
($h \mapsto \widetilde{h}^{[\ell]}$), the rooted alternating subgroups `BSubgroup N ℓ` ($B_\ell$),
and branch subgroups `Gamma N ℓ` ($\Gamma_\ell = \langle \widetilde{H}^{[\ell]}, B_\ell \rangle$).

## Main declarations

- `Papers.arxiv_2509_12161.tildeAut`: recursive homomorphism $h \mapsto \widetilde{h}^{[\ell]}$
- `tildeAut_injective`, `firstLevelPerm_tildeAut`, `sectionAt_tildeAut_x`, `sectionAt_tildeAut_y`,
  `sectionAt_tildeAut_z`, `sectionAt_tildeAut_other`, `tildeAut_smul_zero`, `tildeAut_smul_succ`
- `bAut`, `BSubgroup`, `tildeGamma`, `Gamma`
- `sectionAt_mem_Gamma`, `firstLevelPerm_mem_alternatingGroup`,
  `rootedAut_firstLevelPerm_mem_BSubgroup`

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), Section 4.2, Figure 1 (`action-of-h-tilde.pdf`), and
  Section 6
  (explicit level-$2\ell$ action in `\label{prop:Gamma-eff-res-fin}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12161

public section

open scoped SeqTreeWord

private def tildeAllX {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (k : ℕ) : Prop :=
  ∀ j : Fin m, j.1 < k → w j = Sum.inr .x

private noncomputable def tildeCoord {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (i : Fin m) :
    Alphabet N (ℓ + i.1) :=
  if h0 : i.1 = 0 then w i
  else
    let k := i.1 - 1
    let hk : k < m := by omega
    let _ : Decidable (tildeAllX N ℓ m w k) := Classical.propDecidable _
    if tildeAllX N ℓ m w k then
      if w ⟨k, hk⟩ = Sum.inr .y then
        (phiAction N (ℓ + i.1) h.1 : Equiv.Perm (Alphabet N (ℓ + i.1))) (w i)
      else if w ⟨k, hk⟩ = Sum.inr .z then
        (psiAction N (ℓ + i.1) h.2 : Equiv.Perm (Alphabet N (ℓ + i.1))) (w i)
      else w i
    else w i

private lemma tildeCoord_zero {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (hm : 0 < m) :
    tildeCoord N ℓ m h w ⟨0, hm⟩ = w ⟨0, hm⟩ := by
  simp [tildeCoord]

private lemma tildeCoord_succ {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (k : ℕ) (hk : k + 1 < m) :
    tildeCoord N ℓ m h w ⟨k + 1, hk⟩ =
      let _ : Decidable (tildeAllX N ℓ m w k) := Classical.propDecidable _
      if tildeAllX N ℓ m w k then
        if w ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inr .y then
          (phiAction N (ℓ + (k + 1)) h.1 : Equiv.Perm (Alphabet N (ℓ + (k + 1))))
            (w ⟨k + 1, hk⟩)
        else if w ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inr .z then
          (psiAction N (ℓ + (k + 1)) h.2 : Equiv.Perm (Alphabet N (ℓ + (k + 1))))
            (w ⟨k + 1, hk⟩)
        else w ⟨k + 1, hk⟩
      else w ⟨k + 1, hk⟩ := by
  simp [tildeCoord]

private lemma tildeCoord_allX_iff {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (k : ℕ) :
    tildeAllX N ℓ m (tildeCoord N ℓ m h w) k ↔ tildeAllX N ℓ m w k := by
  induction k with
  | zero => simp [tildeAllX]
  | succ k ih =>
    constructor
    · intro h' j hj
      have hk : tildeAllX N ℓ m w k := ih.mp fun r hr ↦ h' r (Nat.lt_trans hr (Nat.lt_succ_self k))
      by_cases hjk : j.1 < k
      · exact hk j hjk
      · have hj' := h' j hj
        rcases j with ⟨_ | r, hr⟩
        · simpa [tildeCoord] using hj'
        · have hrlt : r < k := by dsimp only at hj; omega
          have hr_m : r < m := Nat.lt_of_succ_lt hr
          have hrx : w ⟨r, hr_m⟩ = Sum.inr .x := hk ⟨r, hr_m⟩ hrlt
          have hallr : tildeAllX N ℓ m w r := fun t ht ↦ hk t (Nat.lt_trans ht hrlt)
          have hxy : w ⟨r, hr_m⟩ ≠ Sum.inr .y := by rw [hrx]; simp
          have hxz : w ⟨r, hr_m⟩ ≠ Sum.inr .z := by rw [hrx]; simp
          rw [tildeCoord_succ] at hj'
          simpa [hallr, hxy, hxz] using hj'
    · intro h' j hj
      rcases j with ⟨_ | r, hr⟩
      · simpa [tildeCoord] using h' ⟨0, hr⟩ hj
      · have hrlt : r < k := by dsimp only at hj; omega
        have hr_m : r < m := Nat.lt_of_succ_lt hr
        have hallr : tildeAllX N ℓ m w r := fun t ht ↦
          h' t (Nat.lt_trans ht (Nat.lt_trans hrlt (Nat.lt_succ_self k)))
        have hwx : w ⟨r, hr_m⟩ = Sum.inr .x :=
          h' ⟨r, hr_m⟩ (Nat.lt_trans hrlt (Nat.lt_succ_self k))
        have hxy : w ⟨r, hr_m⟩ ≠ Sum.inr .y := by rw [hwx]; simp
        have hxz : w ⟨r, hr_m⟩ ≠ Sum.inr .z := by rw [hwx]; simp
        rw [tildeCoord_succ]
        simp only [hallr, ↓reduceIte, hxy, hxz]
        exact h' ⟨r + 1, hr⟩ hj

private lemma tildeCoord_eq_of_allX {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (k : ℕ) (hk : k < m)
    (hall : tildeAllX N ℓ m w k) :
    tildeCoord N ℓ m h w ⟨k, hk⟩ = w ⟨k, hk⟩ := by
  rcases k with _ | r
  · exact tildeCoord_zero N ℓ m h w hk
  · have hr_m : r < m := Nat.lt_of_succ_lt hk
    have hrx : w ⟨r, hr_m⟩ = Sum.inr .x := hall ⟨r, hr_m⟩ (Nat.lt_succ_self r)
    have hallr : tildeAllX N ℓ m w r := fun t ht ↦ hall t (Nat.lt_trans ht (Nat.lt_succ_self r))
    have hxy : w ⟨r, hr_m⟩ ≠ Sum.inr .y := by rw [hrx]; simp
    have hxz : w ⟨r, hr_m⟩ ≠ Sum.inr .z := by rw [hrx]; simp
    rw [tildeCoord_succ]
    simp [hallr, hxy, hxz]

private noncomputable def tildeWordFun {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) (u : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) :
    SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) :=
  ⟨u.1, tildeCoord N ℓ u.1 h u.2⟩

private lemma tildeWordFun_one {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (u : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) :
    tildeWordFun N ℓ 1 u = u := by
  rcases u with ⟨m, w⟩
  dsimp only [tildeWordFun]
  refine SeqTreeWord.ext rfl fun i hi ↦ ?_
  rcases i with _ | k
  · exact tildeCoord_zero N ℓ m 1 w hi
  · change tildeCoord N ℓ m 1 w ⟨k + 1, hi⟩ = w ⟨k + 1, hi⟩
    rw [tildeCoord_succ]
    split_ifs <;> simp

private lemma tildeWordFun_mul {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h₁ h₂ : HGroup G) (u : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) :
    tildeWordFun N ℓ (h₁ * h₂) u = tildeWordFun N ℓ h₁ (tildeWordFun N ℓ h₂ u) := by
  rcases u with ⟨m, w⟩
  dsimp only [tildeWordFun]
  refine SeqTreeWord.ext rfl fun i hi ↦ ?_
  rcases i with _ | k
  · simp [tildeCoord_zero]
  · change tildeCoord N ℓ m (h₁ * h₂) w ⟨k + 1, hi⟩ =
      tildeCoord N ℓ m h₁ (tildeCoord N ℓ m h₂ w) ⟨k + 1, hi⟩
    rw [tildeCoord_succ, tildeCoord_succ, tildeCoord_allX_iff]
    by_cases hall : tildeAllX N ℓ m w k
    · have hk : k < m := Nat.lt_of_succ_lt hi
      have hcoord := tildeCoord_eq_of_allX N ℓ m h₂ w k hk hall
      simp only [hall, ↓reduceIte, hcoord]
      by_cases hy : w ⟨k, hk⟩ = Sum.inr .y
      · simp [tildeCoord_succ, hall, hy]
      · by_cases hz : w ⟨k, hk⟩ = Sum.inr .z
        · simp [tildeCoord_succ, hall, hz]
        · simp [tildeCoord_succ, hall, hy, hz]
    · simp only [hall, ↓reduceIte, tildeCoord_succ]

private lemma tildeWordFun_isPrefix {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) {u v : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)} (huv : u ≤_pref v) :
    tildeWordFun N ℓ h u ≤_pref tildeWordFun N ℓ h v := by
  rw [SeqTreeWord.isPrefix_iff] at huv ⊢
  obtain ⟨hle, heq⟩ := huv
  dsimp only [tildeWordFun]
  refine ⟨hle, fun i ↦ ?_⟩
  rcases i with ⟨_ | k, hi⟩
  · change tildeCoord N ℓ u.1 h u.2 ⟨0, hi⟩ = tildeCoord N ℓ v.1 h v.2 ⟨0, lt_of_lt_of_le hi hle⟩
    rw [tildeCoord_zero, tildeCoord_zero]
    exact heq ⟨0, hi⟩
  · have hk_u : k < u.1 := Nat.lt_of_succ_lt hi
    have hi_v : k + 1 < v.1 := lt_of_lt_of_le hi hle
    have hiff : tildeAllX N ℓ u.1 u.2 k ↔ tildeAllX N ℓ v.1 v.2 k := by
      constructor
      · intro hu j hj
        have hju : j.1 < u.1 := Nat.lt_trans hj hk_u
        rw [← heq ⟨j.1, hju⟩]; exact hu ⟨j.1, hju⟩ hj
      · intro hv j hj
        rw [heq j]; exact hv ⟨j.1, lt_of_lt_of_le j.2 hle⟩ hj
    have hwk := heq ⟨k, hk_u⟩
    have hwi := heq ⟨k + 1, hi⟩
    change tildeCoord N ℓ u.1 h u.2 ⟨k + 1, hi⟩ = tildeCoord N ℓ v.1 h v.2 ⟨k + 1, hi_v⟩
    rw [tildeCoord_succ, tildeCoord_succ, hiff]
    by_cases hall : tildeAllX N ℓ v.1 v.2 k
    · simp only [hall, ↓reduceIte]
      have hy_iff : u.2 ⟨k, hk_u⟩ = Sum.inr .y ↔
          v.2 ⟨k, Nat.lt_of_succ_lt hi_v⟩ = Sum.inr .y := by rw [hwk]
      have hz_iff : u.2 ⟨k, hk_u⟩ = Sum.inr .z ↔
          v.2 ⟨k, Nat.lt_of_succ_lt hi_v⟩ = Sum.inr .z := by rw [hwk]
      simp only [hy_iff, hz_iff]
      by_cases hy : v.2 ⟨k, Nat.lt_of_succ_lt hi_v⟩ = Sum.inr .y
      · simp only [hy, ↓reduceIte]; exact congrArg _ hwi
      · by_cases hz : v.2 ⟨k, Nat.lt_of_succ_lt hi_v⟩ = Sum.inr .z
        · have hzy : (Sum.inr Extra5.z : Alphabet N (ℓ + k)) ≠ Sum.inr .y := by simp
          simp only [hz, ↓reduceIte, hzy]
          exact congrArg _ hwi
        · simp only [hy, hz, ↓reduceIte]; exact hwi
    · simp only [hall, ↓reduceIte, hwi]

/-- The recursive homomorphism $h \mapsto \widetilde{h}^{[\ell]}$ from $H = G \times A$ into
$\mathrm{Aut}(\mathcal{T}_X^{[\ell]})$ (Section 4.2 of `arXiv:2509.12161v2`). -/
noncomputable def tildeAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    HGroup G →* SeqTreeAut (SeqTreeShift (Alphabet N) ℓ) where
  toFun h :=
    ⟨{ toFun := tildeWordFun N ℓ h
       invFun := tildeWordFun N ℓ h⁻¹
       left_inv := fun u ↦ by
         rw [← tildeWordFun_mul, inv_mul_cancel, tildeWordFun_one]
       right_inv := fun u ↦ by
         rw [← tildeWordFun_mul, mul_inv_cancel, tildeWordFun_one] },
     ⟨fun _ ↦ rfl, fun _ _ huv ↦ tildeWordFun_isPrefix N ℓ h huv⟩⟩
  map_one' := SeqTreeAut.ext fun u ↦ tildeWordFun_one N ℓ u
  map_mul' h₁ h₂ := SeqTreeAut.ext fun u ↦ tildeWordFun_mul N ℓ h₁ h₂ u

private lemma equiv_cast_symm {X : ℕ → Type*} {a b : ℕ} {hab : a = b} (x : X b) :
    (Equiv.cast (congrArg X hab)).symm x = Equiv.cast (congrArg X hab.symm) x := by
  subst hab; rfl

private lemma tildeAut_snd {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G)
    (v : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) (i : ℕ)
    (hi : i < (tildeAut N ℓ h v).1) (hiv : i < v.1) :
    (tildeAut N ℓ h v).2 ⟨i, hi⟩ = tildeCoord N ℓ v.1 h v.2 ⟨i, hiv⟩ :=
  rfl

private lemma seqTreeWord_snd_eq {X : ℕ → Type*} {u v : SeqTreeWord X} (h : u = v)
    (i : ℕ) (hu : i < u.1) (hv : i < v.1) :
    u.2 ⟨i, hu⟩ = v.2 ⟨i, hv⟩ := by
  subst h; rfl

private lemma cons_snd_zero {X : ℕ → Type*} (d : X 0) (w : SeqTreeWord (SeqTreeShift X 1))
    (h0 : 0 < (SeqTreeWord.cons d w).1) :
    (SeqTreeWord.cons d w).2 ⟨0, h0⟩ = d := by
  have hcons := SeqTreeWord.cons_def d w
  have h0' : 0 < (SeqTreeWord.append (LevelWord.singletonEquiv d) w).1 :=
    (congrArg Sigma.fst hcons).symm ▸ h0
  have heq := SeqTreeWord.append_snd_lt (LevelWord.singletonEquiv d) w h0' Nat.one_pos
  change _ = LevelWord.singletonEquiv d 0 at heq
  rw [LevelWord.singletonEquiv_zero] at heq
  exact (seqTreeWord_snd_eq hcons 0 h0 h0').trans heq

private lemma cons_snd_add {X : ℕ → Type*} (d : X 0) (w : SeqTreeWord (SeqTreeShift X 1))
    (j : ℕ) (hj : 1 + j < (SeqTreeWord.cons d w).1) :
    (SeqTreeWord.cons d w).2 ⟨1 + j, hj⟩ =
      w.2 ⟨j, Nat.lt_of_add_lt_add_left (hj.trans_eq (SeqTreeWord.fst_cons d w))⟩ :=
  SeqTreeWord.append_snd_add (LevelWord.singletonEquiv d) w j hj

private lemma cons_snd_succ {X : ℕ → Type*} (d : X 0) (w : SeqTreeWord (SeqTreeShift X 1))
    (j : ℕ) (hj : j + 1 < (SeqTreeWord.cons d w).1) :
    (SeqTreeWord.cons d w).2 ⟨j + 1, hj⟩ =
      Equiv.cast (congrArg X (Nat.add_comm 1 j))
        (w.2 ⟨j, by simp only [SeqTreeWord.fst_cons] at hj; omega⟩) := by
  have hj' : 1 + j < (SeqTreeWord.cons d w).1 := by
    simpa only [SeqTreeWord.fst_cons, Nat.add_comm j 1] using hj
  have hca := LevelWord.cast_apply (SeqTreeWord.cons d w).2 (Nat.add_comm j 1) hj hj'
  rw [← hca, cons_snd_add d w j hj']

@[simp]
theorem firstLevelPerm_tildeAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) :
    (tildeAut N ℓ h).firstLevelPerm = 1 := by
  ext d
  have h1 : tildeAut N ℓ h (SeqTreeWord.cons d SeqTreeWord.nil) =
      SeqTreeWord.cons d SeqTreeWord.nil := by
    refine SeqTreeWord.ext (SeqTreeAut.length_apply _ _) fun i hi ↦ ?_
    have hi0 : i = 0 := by
      have hi1 : i < (SeqTreeWord.cons d SeqTreeWord.nil).1 := by
        simpa [SeqTreeAut.length_apply] using hi
      simp only [SeqTreeWord.fst_cons, SeqTreeWord.fst_nil, Nat.add_zero] at hi1
      omega
    subst hi0
    have hiv : 0 < (SeqTreeWord.cons d (SeqTreeWord.nil :
        SeqTreeWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1))).1 := by simp
    rw [tildeAut_snd N ℓ h _ 0 hi hiv, tildeCoord_zero]
  have h2 := (SeqTreeAut.apply_cons (tildeAut N ℓ h) d SeqTreeWord.nil).symm.trans h1
  have h3 := congrArg (fun w : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) ↦
    (if hw : 0 < w.1 then some (w.2 ⟨0, hw⟩) else none : Option (Alphabet N ℓ))) h2
  have hpos1 : 0 < (SeqTreeWord.cons ((tildeAut N ℓ h).firstLevelPerm d)
      ((tildeAut N ℓ h).restrictLetter d SeqTreeWord.nil)).1 := by simp
  have hpos2 : 0 < (SeqTreeWord.cons d (SeqTreeWord.nil :
      SeqTreeWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1))).1 := by simp
  rw [dite_eq_left_of_eq_true (eq_true hpos1), dite_eq_left_of_eq_true (eq_true hpos2),
    cons_snd_zero, cons_snd_zero] at h3
  exact Option.some.inj h3

private lemma smul_levelWord_snd {X : ℕ → Type*} (g : SeqTreeAut X) {m : ℕ}
    (w : LevelWord X m) (i : Fin m) :
    (g • w) i = (g ⟨m, w⟩).2 ⟨i.1, (SeqTreeAut.length_apply g ⟨m, w⟩).symm ▸ i.2⟩ :=
  seqTreeWord_snd_eq (SeqTreeAut.mk_smul_levelWord g w) i.1 i.2 _

@[simp]
theorem tildeAut_smul_zero {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (hm : 0 < m) :
    (tildeAut N ℓ h • w) ⟨0, hm⟩ = w ⟨0, hm⟩ := by
  rw [smul_levelWord_snd, tildeAut_snd N ℓ h ⟨m, w⟩ 0 _ hm, tildeCoord_zero]

theorem tildeAut_smul_succ {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ)
    (h : HGroup G) (w : LevelWord (SeqTreeShift (Alphabet N) ℓ) m) (k : ℕ) (hk : k + 1 < m) :
    (tildeAut N ℓ h • w) ⟨k + 1, hk⟩ =
      let _ : Decidable (∀ j : Fin m, j.1 < k → w j = Sum.inr .x) := Classical.propDecidable _
      if ∀ j : Fin m, j.1 < k → w j = Sum.inr .x then
        if w ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inr .y then
          (phiAction N (ℓ + (k + 1)) h.1 : Equiv.Perm (Alphabet N (ℓ + (k + 1))))
            (w ⟨k + 1, hk⟩)
        else if w ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inr .z then
          (psiAction N (ℓ + (k + 1)) h.2 : Equiv.Perm (Alphabet N (ℓ + (k + 1))))
            (w ⟨k + 1, hk⟩)
        else w ⟨k + 1, hk⟩
      else w ⟨k + 1, hk⟩ := by
  rw [smul_levelWord_snd, tildeAut_snd N ℓ h ⟨m, w⟩ (k + 1) _ hk]
  exact tildeCoord_succ N ℓ m h w k hk

private lemma cast_alphabet_eq_inr_iff {G : Type*} [Group G] (N : ResidualChain G)
    {a b : ℕ} (hab : a = b) (x : Alphabet N a) (e : Extra5) :
    Equiv.cast (congrArg (Alphabet N) hab) x = Sum.inr e ↔ x = Sum.inr e := by
  subst hab; rfl

private lemma tildeAut_cons_eq {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) (d : Alphabet N ℓ)
    (R : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1)))
    (hR : ∀ u : SeqTreeWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1),
      tildeAut N ℓ h (SeqTreeWord.cons d u) =
        SeqTreeWord.cons d ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm R u)) :
    sectionAt N ℓ (tildeAut N ℓ h) d = R := by
  apply (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm.injective
  rw [sectionAt_def, MulEquiv.symm_apply_apply, SeqTreeAut.restrictLetter_def]
  symm
  rw [SeqTreeAut.eq_restrict_iff]
  intro u
  rw [SeqTreeAut.smul_singletonEquiv, firstLevelPerm_tildeAut, Equiv.Perm.coe_one, id_eq]
  exact hR u

private lemma cons_succ_word {X : ℕ → Type*} (m : ℕ) (g : LevelWord X (m + 1)) :
    (⟨m + 1, g⟩ : SeqTreeWord X) =
      SeqTreeWord.cons (g ⟨0, Nat.succ_pos m⟩)
        (⟨m, fun j : Fin m ↦ g ⟨1 + j.1, by omega⟩⟩ : SeqTreeWord (SeqTreeShift X 1)) := by
  refine SeqTreeWord.ext (Nat.add_comm m 1) fun i hi ↦ ?_
  rcases i with _ | r
  · rw [cons_snd_zero]
  · rw [cons_snd_succ]
    exact (LevelWord.cast_apply g (Nat.add_comm r 1) hi _).symm

private lemma shiftAddMulEquiv_symm_snd {X : ℕ → Type*} (ℓ : ℕ)
    (γ : SeqTreeAut (SeqTreeShift X (ℓ + 1))) (m : ℕ)
    (g : LevelWord (SeqTreeShift (SeqTreeShift X ℓ) 1) m)
    (r : ℕ) (hr : r < ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm γ ⟨m, g⟩).1)
    (hrm : r < (γ (SeqTreeWord.relabelEquiv
      (fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ 1 k).symm)) ⟨m, g⟩)).1) :
    ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm γ ⟨m, g⟩).2 ⟨r, hr⟩ =
      Equiv.cast (congrArg X (Nat.add_assoc ℓ 1 r))
        ((γ (SeqTreeWord.relabelEquiv
          (fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ 1 k).symm)) ⟨m, g⟩)).2
          ⟨r, hrm⟩) :=
  equiv_cast_symm (hab := (Nat.add_assoc ℓ 1 r).symm)
    ((γ (SeqTreeWord.relabelEquiv
      (fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ 1 k).symm)) ⟨m, g⟩)).2 ⟨r, hrm⟩)

private lemma perm_cast_bridge (X : ℕ → Type*) (u v w : ℕ) (huv : u = v) (huw : u = w)
    (h1 : X u = X v) (h2 : X u = X v) (h3 : X w = X u) (h4 : X u = X w)
    (p : ∀ n, Equiv.Perm (X n)) (x : X u) :
    p v (Equiv.cast h1 x) = Equiv.cast h2 (Equiv.cast h3 (p w (Equiv.cast h4 x))) := by
  subst huv; subst huw; rfl

private lemma id_cast_bridge (X : ℕ → Type*) (u v w : ℕ) (huv : u = v) (huw : u = w)
    (h1 : X u = X v) (h2 : X u = X v) (h3 : X w = X u) (h4 : X u = X w) (x : X u) :
    Equiv.cast h1 x = Equiv.cast h2 (Equiv.cast h3 (Equiv.cast h4 x)) := by
  subst huv; subst huw; rfl

private lemma cast_shift_word_eq (X : ℕ → Type*) (u v v' w₁ w : ℕ)
    (huv : u = v) (hvv' : v = v') (huw₁ : u = w₁) (hw₁w : w₁ = w)
    (hx : X u = X v) (h1 : X v = X v') (h2 : X v = X v') (h3 : X w = X v)
    (h4 : X w₁ = X w) (h5 : X u = X w₁)
    (x : X u) (y : X v) (hy : Equiv.cast hx x = y) :
    Equiv.cast h1 y = Equiv.cast h2 (Equiv.cast h3 (Equiv.cast h4 (Equiv.cast h5 x))) := by
  subst huv; subst hvv'; subst huw₁; subst hw₁w; subst hy; rfl

private lemma tildeAut_cons_x {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) (u : SeqTreeWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1)) :
    tildeAut N ℓ h (SeqTreeWord.cons (Sum.inr .x) u) =
      SeqTreeWord.cons (Sum.inr .x)
        ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (tildeAut N (ℓ + 1) h) u) := by
  rcases u with ⟨m, g⟩
  let e : ∀ k, SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1 k ≃
      SeqTreeShift (Alphabet N) (ℓ + 1) k :=
    fun k ↦ Equiv.cast (congrArg (Alphabet N) (Nat.add_assoc ℓ 1 k).symm)
  let f : LevelWord (SeqTreeShift (Alphabet N) (ℓ + 1)) m := fun j ↦ e j.1 (g j)
  let v : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) := SeqTreeWord.cons (Sum.inr .x) ⟨m, g⟩
  let rhs : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) :=
    SeqTreeWord.cons (Sum.inr Extra5.x : Alphabet N ℓ)
      ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (tildeAut N (ℓ + 1) h) ⟨m, g⟩)
  have hv_fst : v.1 = 1 + m := SeqTreeWord.fst_cons _ _
  have hv0 : 0 < v.1 := hv_fst.symm ▸ by omega
  have hmem : ∀ r, r < m → r + 1 < v.1 := fun r hr ↦ hv_fst.symm ▸ by omega
  have hmem1 : ∀ r, r < m → 1 + r < v.1 := fun r hr ↦ hv_fst.symm ▸ by omega
  have hlen_sub : ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm
      (tildeAut N (ℓ + 1) h) ⟨m, g⟩).1 = m := by
    change ((SeqTreeWord.relabelEquiv e).symm
      (tildeAut N (ℓ + 1) h (SeqTreeWord.relabelEquiv e ⟨m, g⟩))).1 = m
    rw [SeqTreeWord.relabelEquiv_symm, SeqTreeWord.fst_relabelEquiv, SeqTreeAut.length_apply,
      SeqTreeWord.fst_relabelEquiv]
  have hlen_rhs : rhs.1 = 1 + m := by
    change 1 + ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (tildeAut N (ℓ + 1) h) ⟨m, g⟩).1 = 1 + m
    rw [hlen_sub]
  have hlen : (tildeAut N ℓ h v).1 = rhs.1 := by
    rw [SeqTreeAut.length_apply, hlen_rhs]; rfl
  have hv_zero : v.2 ⟨0, hv0⟩ = Sum.inr .x := cons_snd_zero _ _ _
  have hv_succ : ∀ (j : ℕ) (hj : j < m), v.2 ⟨1 + j, hmem1 j hj⟩ = g ⟨j, hj⟩ :=
    fun j hj ↦ cons_snd_add _ _ j _
  have hv_succ' : ∀ (j : ℕ) (hj : j < m),
      v.2 ⟨j + 1, hmem j hj⟩ =
        Equiv.cast (congrArg (Alphabet N) (congrArg (ℓ + ·) (Nat.add_comm 1 j)))
          (g ⟨j, hj⟩) := by
    intro j hj
    rw [cons_snd_succ]
  refine SeqTreeWord.ext hlen fun i hi ↦ ?_
  have hiv : i < v.1 := by simpa only [SeqTreeAut.length_apply] using hi
  rw [tildeAut_snd N ℓ h v i hi hiv]
  rcases i with _ | j
  · rw [tildeCoord_zero, hv_zero, cons_snd_zero]
  · have hjm : j < m := by
      have hj1 : j + 1 < 1 + m := hv_fst ▸ hiv
      omega
    have hj_rot : j < (tildeAut N (ℓ + 1) h (SeqTreeWord.relabelEquiv e ⟨m, g⟩)).1 := by
      rw [SeqTreeAut.length_apply, SeqTreeWord.fst_relabelEquiv]; exact hjm
    have hre : (tildeAut N (ℓ + 1) h (SeqTreeWord.relabelEquiv e ⟨m, g⟩)).2 ⟨j, hj_rot⟩ =
        tildeCoord N (ℓ + 1) m h f ⟨j, hjm⟩ :=
      rfl
    rw [cons_snd_succ, shiftAddMulEquiv_symm_snd ℓ (tildeAut N (ℓ + 1) h) m g j _ hj_rot, hre]
    rcases j with _ | k
    · have hall0 : tildeAllX N ℓ v.1 v.2 0 := fun r hr ↦ absurd hr (Nat.not_lt_zero _)
      have hxy0 : v.2 ⟨0, hv0⟩ ≠ Sum.inr .y := by rw [hv_zero]; simp
      have hxz0 : v.2 ⟨0, hv0⟩ ≠ Sum.inr .z := by rw [hv_zero]; simp
      rw [tildeCoord_succ, tildeCoord_zero]
      simp only [hall0, ↓reduceIte, hxy0, hxz0]
      rw [hv_succ 0 hjm]
      rfl
    · have hall_iff : tildeAllX N ℓ v.1 v.2 (k + 1) ↔ tildeAllX N (ℓ + 1) m f k := by
        constructor
        · intro hall r hr
          have hmemr := hall ⟨r.1 + 1, hmem r.1 r.2⟩ (by dsimp only; omega)
          rw [hv_succ' r.1 r.2] at hmemr
          have hgx := (cast_alphabet_eq_inr_iff N
            (congrArg (ℓ + ·) (Nat.add_comm 1 r.1)) (g r) .x).mp hmemr
          exact (cast_alphabet_eq_inr_iff N (Nat.add_assoc ℓ 1 r.1).symm (g r) .x).mpr hgx
        · intro hall r hr
          rcases r with ⟨_ | t, ht⟩
          · exact hv_zero
          · have htk : t < k := by dsimp only at hr; omega
            have htm : t < m := by
              have ht1 : t + 1 < 1 + m := hv_fst ▸ ht
              omega
            have hmemt := hall ⟨t, htm⟩ htk
            have hgx := (cast_alphabet_eq_inr_iff N (Nat.add_assoc ℓ 1 t).symm
              (g ⟨t, htm⟩) .x).mp hmemt
            rw [hv_succ' t htm]
            exact (cast_alphabet_eq_inr_iff N
              (congrArg (ℓ + ·) (Nat.add_comm 1 t)) (g ⟨t, htm⟩) .x).mpr hgx
      have hkm : k < m := by omega
      have hpy : v.2 ⟨k + 1, hmem k hkm⟩ = Sum.inr .y ↔ f ⟨k, hkm⟩ = Sum.inr .y := by
        rw [hv_succ' k hkm]
        exact (cast_alphabet_eq_inr_iff N
          (congrArg (ℓ + ·) (Nat.add_comm 1 k)) (g ⟨k, hkm⟩) .y).trans
          (cast_alphabet_eq_inr_iff N (Nat.add_assoc ℓ 1 k).symm (g ⟨k, hkm⟩) .y).symm
      have hpz : v.2 ⟨k + 1, hmem k hkm⟩ = Sum.inr .z ↔ f ⟨k, hkm⟩ = Sum.inr .z := by
        rw [hv_succ' k hkm]
        exact (cast_alphabet_eq_inr_iff N
          (congrArg (ℓ + ·) (Nat.add_comm 1 k)) (g ⟨k, hkm⟩) .z).trans
          (cast_alphabet_eq_inr_iff N (Nat.add_assoc ℓ 1 k).symm (g ⟨k, hkm⟩) .z).symm
      rw [tildeCoord_succ]
      change (let _ : Decidable (tildeAllX N ℓ v.1 v.2 (k + 1)) := Classical.propDecidable _
        if tildeAllX N ℓ v.1 v.2 (k + 1) then _ else _) =
        Equiv.cast _ (Equiv.cast _ (tildeCoord N (ℓ + 1) m h f ⟨k + 1, hjm⟩))
      rw [tildeCoord_succ]
      by_cases hall : tildeAllX N (ℓ + 1) m f k
      · have hall' : tildeAllX N ℓ v.1 v.2 (k + 1) := hall_iff.mpr hall
        simp only [hall, hall', ↓reduceIte]
        by_cases hy : f ⟨k, hkm⟩ = Sum.inr .y
        · have hy' : v.2 ⟨k + 1, hmem k hkm⟩ = Sum.inr .y := hpy.mpr hy
          simp only [hy, hy', ↓reduceIte]
          rw [hv_succ' (k + 1) hjm]
          exact perm_cast_bridge (Alphabet N)
            (ℓ + (1 + (k + 1))) (ℓ + (k + 1 + 1)) (ℓ + 1 + (k + 1))
            (by omega) (by omega) _ _ _ _
            (fun n ↦ (phiAction N n h.1 : Equiv.Perm (Alphabet N n))) (g ⟨k + 1, hjm⟩)
        · have hy' : v.2 ⟨k + 1, hmem k hkm⟩ ≠ Sum.inr .y := mt hpy.mp hy
          simp only [hy, hy', ↓reduceIte]
          by_cases hz : f ⟨k, hkm⟩ = Sum.inr .z
          · have hz' : v.2 ⟨k + 1, hmem k hkm⟩ = Sum.inr .z := hpz.mpr hz
            simp only [hz, hz', ↓reduceIte]
            rw [hv_succ' (k + 1) hjm]
            exact perm_cast_bridge (Alphabet N)
              (ℓ + (1 + (k + 1))) (ℓ + (k + 1 + 1)) (ℓ + 1 + (k + 1))
              (by omega) (by omega) _ _ _ _
              (fun n ↦ (psiAction N n h.2 : Equiv.Perm (Alphabet N n))) (g ⟨k + 1, hjm⟩)
          · have hz' : v.2 ⟨k + 1, hmem k hkm⟩ ≠ Sum.inr .z := mt hpz.mp hz
            simp only [hz, hz', ↓reduceIte]
            rw [hv_succ' (k + 1) hjm]
            exact id_cast_bridge (Alphabet N)
              (ℓ + (1 + (k + 1))) (ℓ + (k + 1 + 1)) (ℓ + 1 + (k + 1))
              (by omega) (by omega) _ _ _ _ (g ⟨k + 1, hjm⟩)
      · have hall' : ¬ tildeAllX N ℓ v.1 v.2 (k + 1) := mt hall_iff.mp hall
        simp only [hall, hall', ↓reduceIte]
        rw [hv_succ' (k + 1) hjm]
        exact id_cast_bridge (Alphabet N)
          (ℓ + (1 + (k + 1))) (ℓ + (k + 1 + 1)) (ℓ + 1 + (k + 1))
          (by omega) (by omega) _ _ _ _ (g ⟨k + 1, hjm⟩)

private lemma tildeAut_cons_rooted_yz {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) {d : Alphabet N ℓ} (hdyz : d = Sum.inr .y ∨ d = Sum.inr .z)
    (σ : Equiv.Perm (Alphabet N (ℓ + 1)))
    (hσ : d = Sum.inr .y ∧ σ = (phiAction N (ℓ + 1) h.1 : Equiv.Perm (Alphabet N (ℓ + 1))) ∨
      d = Sum.inr .z ∧ σ = (psiAction N (ℓ + 1) h.2 : Equiv.Perm (Alphabet N (ℓ + 1))))
    (u : SeqTreeWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1)) :
    tildeAut N ℓ h (SeqTreeWord.cons d u) =
      SeqTreeWord.cons d ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (SeqTreeAut.rootedAut σ) u) := by
  rcases u with ⟨m, g⟩
  let e : ∀ k, SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1 k ≃
      SeqTreeShift (Alphabet N) (ℓ + 1) k :=
    fun k ↦ Equiv.cast (congrArg (Alphabet N) (Nat.add_assoc ℓ 1 k).symm)
  let v : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) := SeqTreeWord.cons d ⟨m, g⟩
  let rhs : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) :=
    SeqTreeWord.cons d ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (SeqTreeAut.rootedAut σ) ⟨m, g⟩)
  have hv_fst : v.1 = 1 + m := SeqTreeWord.fst_cons _ _
  have hv0 : 0 < v.1 := hv_fst.symm ▸ by omega
  have hmem : ∀ r, r < m → r + 1 < v.1 := fun r hr ↦ hv_fst.symm ▸ by omega
  have hmem1 : ∀ r, r < m → 1 + r < v.1 := fun r hr ↦ hv_fst.symm ▸ by omega
  have hv_zero : v.2 ⟨0, hv0⟩ = d := cons_snd_zero _ _ _
  have hv_succ : ∀ (j : ℕ) (hj : j < m), v.2 ⟨1 + j, hmem1 j hj⟩ = g ⟨j, hj⟩ :=
    fun j hj ↦ cons_snd_add _ _ j _
  have hv_succ' : ∀ (j : ℕ) (hj : j < m),
      v.2 ⟨j + 1, hmem j hj⟩ =
        Equiv.cast (congrArg (Alphabet N) (congrArg (ℓ + ·) (Nat.add_comm 1 j)))
          (g ⟨j, hj⟩) := by
    intro j hj
    rw [cons_snd_succ]
  have hdx : d ≠ Sum.inr .x := by rcases hdyz with rfl | rfl <;> simp
  have hnotall : ∀ r : ℕ, 1 ≤ r → ¬ tildeAllX N ℓ v.1 v.2 r := fun r hr hall ↦
    hdx (hv_zero ▸ hall ⟨0, hv0⟩ hr)
  have hlen_sub : ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm
      (SeqTreeAut.rootedAut σ) ⟨m, g⟩).1 = m := by
    change ((SeqTreeWord.relabelEquiv e).symm
      (SeqTreeAut.rootedAut σ (SeqTreeWord.relabelEquiv e ⟨m, g⟩))).1 = m
    rw [SeqTreeWord.relabelEquiv_symm, SeqTreeWord.fst_relabelEquiv, SeqTreeAut.length_apply,
      SeqTreeWord.fst_relabelEquiv]
  have hlen_rhs : rhs.1 = 1 + m := by
    change 1 + ((SeqTreeAut.shiftAddMulEquiv ℓ 1).symm
      (SeqTreeAut.rootedAut σ) ⟨m, g⟩).1 = 1 + m
    rw [hlen_sub]
  have hlen : (tildeAut N ℓ h v).1 = rhs.1 := by
    rw [SeqTreeAut.length_apply, hlen_rhs]; rfl
  refine SeqTreeWord.ext hlen fun i hi ↦ ?_
  have hiv : i < v.1 := by simpa only [SeqTreeAut.length_apply] using hi
  rw [tildeAut_snd N ℓ h v i hi hiv]
  rcases i with _ | j
  · rw [tildeCoord_zero, hv_zero, cons_snd_zero]
  · have hjm : j < m := by
      have hj1 : j + 1 < 1 + m := hv_fst ▸ hiv
      omega
    rcases m with _ | m'
    · exact absurd hjm (Nat.not_lt_zero _)
    · let u' : SeqTreeWord (SeqTreeShift (Alphabet N) (ℓ + 1)) :=
        SeqTreeWord.cons (e 0 (g ⟨0, Nat.succ_pos m'⟩))
          ⟨m', fun r : Fin m' ↦ e (1 + r.1) (g ⟨1 + r.1, by omega⟩)⟩
      have hu' : SeqTreeWord.relabelEquiv e ⟨m' + 1, g⟩ = u' :=
        cons_succ_word m' (SeqTreeWord.relabelEquiv e ⟨m' + 1, g⟩).2
      have hrot_u' : SeqTreeAut.rootedAut σ (SeqTreeWord.relabelEquiv e ⟨m' + 1, g⟩) =
          SeqTreeWord.cons (σ (e 0 (g ⟨0, Nat.succ_pos m'⟩)))
            ⟨m', fun r : Fin m' ↦ e (1 + r.1) (g ⟨1 + r.1, by omega⟩)⟩ := by
        rw [hu', SeqTreeAut.rootedAut_cons]
      have hj_rot : j < (SeqTreeAut.rootedAut σ (SeqTreeWord.relabelEquiv e ⟨m' + 1, g⟩)).1 := by
        rw [SeqTreeAut.length_apply, SeqTreeWord.fst_relabelEquiv]; exact hjm
      rw [cons_snd_succ,
        shiftAddMulEquiv_symm_snd ℓ (SeqTreeAut.rootedAut σ) (m' + 1) g j _ hj_rot]
      rcases j with _ | k
      · have hrot0 := (seqTreeWord_snd_eq hrot_u' 0 hj_rot (by simp)).trans
          (cons_snd_zero _ _ _)
        rw [hrot0]
        have hall0 : tildeAllX N ℓ v.1 v.2 0 := fun r hr ↦ absurd hr (Nat.not_lt_zero _)
        rw [tildeCoord_succ]
        simp only [hall0, ↓reduceIte, hv_zero]
        rw [hv_succ 0 hjm]
        rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [↓reduceIte]; rfl
        · have hzy : (Sum.inr Extra5.z : Alphabet N ℓ) ≠ Sum.inr .y := by simp
          simp only [hzy, ↓reduceIte]; rfl
      · have hrot_k := (seqTreeWord_snd_eq hrot_u' (k + 1) hj_rot (by simp; omega)).trans
          (cons_snd_succ _ _ k _)
        rw [hrot_k]
        have hall_not : ¬ tildeAllX N ℓ v.1 v.2 (k + 1) := hnotall (k + 1) (by omega)
        rw [tildeCoord_succ]
        simp only [hall_not, ↓reduceIte]
        rw [hv_succ' (k + 1) hjm]
        dsimp only [e]
        have hcast_g := LevelWord.cast_apply g (Nat.add_comm k 1) hjm (by omega)
        exact cast_shift_word_eq (Alphabet N)
          (ℓ + (1 + (1 + k))) (ℓ + (1 + (k + 1))) (ℓ + (k + 1 + 1))
          (ℓ + 1 + (1 + k)) (ℓ + 1 + (k + 1))
          (by omega) (by omega) (by omega) (by omega)
          _ _ _ _ _ _
          (g ⟨1 + k, by omega⟩) (g ⟨k + 1, hjm⟩) hcast_g

@[simp]
theorem sectionAt_tildeAut_x {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) :
    sectionAt N ℓ (tildeAut N ℓ h) (Sum.inr .x) = tildeAut N (ℓ + 1) h :=
  tildeAut_cons_eq N ℓ h (Sum.inr .x) (tildeAut N (ℓ + 1) h) (tildeAut_cons_x N ℓ h)

@[simp]
theorem sectionAt_tildeAut_y {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) :
    sectionAt N ℓ (tildeAut N ℓ h) (Sum.inr .y) =
      SeqTreeAut.rootedAut (phiAction N (ℓ + 1) h.1 : Equiv.Perm (Alphabet N (ℓ + 1))) :=
  tildeAut_cons_eq N ℓ h (Sum.inr .y) _
    (tildeAut_cons_rooted_yz N ℓ h (Or.inl rfl) _ (Or.inl ⟨rfl, rfl⟩))

@[simp]
theorem sectionAt_tildeAut_z {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) :
    sectionAt N ℓ (tildeAut N ℓ h) (Sum.inr .z) =
      SeqTreeAut.rootedAut (psiAction N (ℓ + 1) h.2 : Equiv.Perm (Alphabet N (ℓ + 1))) :=
  tildeAut_cons_eq N ℓ h (Sum.inr .z) _
    (tildeAut_cons_rooted_yz N ℓ h (Or.inr rfl) _ (Or.inr ⟨rfl, rfl⟩))

theorem sectionAt_tildeAut_other {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) {d : Alphabet N ℓ} (hdx : d ≠ Sum.inr .x) (hdy : d ≠ Sum.inr .y)
    (hdz : d ≠ Sum.inr .z) :
    sectionAt N ℓ (tildeAut N ℓ h) d = 1 := by
  refine tildeAut_cons_eq N ℓ h d 1 fun ⟨m, g⟩ ↦ ?_
  rw [map_one, SeqTreeAut.one_apply]
  let v : SeqTreeWord (SeqTreeShift (Alphabet N) ℓ) := SeqTreeWord.cons d ⟨m, g⟩
  have hv_fst : v.1 = 1 + m := SeqTreeWord.fst_cons _ _
  have hv0 : 0 < v.1 := hv_fst.symm ▸ by omega
  have hv_zero : v.2 ⟨0, hv0⟩ = d := cons_snd_zero _ _ _
  have hlen : (tildeAut N ℓ h v).1 = v.1 := SeqTreeAut.length_apply _ _
  refine SeqTreeWord.ext hlen fun i hi ↦ ?_
  have hiv : i < v.1 := by simpa only [SeqTreeAut.length_apply] using hi
  rw [tildeAut_snd N ℓ h v i hi hiv]
  rcases i with _ | j
  · exact tildeCoord_zero N ℓ v.1 h v.2 hiv
  · rw [tildeCoord_succ]
    rcases j with _ | k
    · have hall0 : tildeAllX N ℓ v.1 v.2 0 := fun r hr ↦ absurd hr (Nat.not_lt_zero _)
      have hvy : v.2 ⟨0, hv0⟩ ≠ Sum.inr .y := hv_zero ▸ hdy
      have hvz : v.2 ⟨0, hv0⟩ ≠ Sum.inr .z := hv_zero ▸ hdz
      simp only [hall0, ↓reduceIte, hvy, hvz]
      rfl
    · have hnot : ¬ tildeAllX N ℓ v.1 v.2 (k + 1) := fun hall ↦
        hdx (hv_zero ▸ hall ⟨0, hv0⟩ (Nat.zero_lt_succ k))
      simp only [hnot, ↓reduceIte]
      rfl

@[simp]
theorem sectionAt_tildeAut_inl {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) (q : Q N ℓ) :
    sectionAt N ℓ (tildeAut N ℓ h) (Sum.inl q) = 1 :=
  sectionAt_tildeAut_other N ℓ h (by simp) (by simp) (by simp)

@[simp]
theorem sectionAt_tildeAut_p {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) :
    sectionAt N ℓ (tildeAut N ℓ h) (Sum.inr .p) = 1 :=
  sectionAt_tildeAut_other N ℓ h (by simp) (by simp) (by simp)

@[simp]
theorem sectionAt_tildeAut_q {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) :
    sectionAt N ℓ (tildeAut N ℓ h) (Sum.inr .q) = 1 :=
  sectionAt_tildeAut_other N ℓ h (by simp) (by simp) (by simp)

private lemma tildeAut_eq_one_mem {G : Type*} [Group G] (N : ResidualChain G) :
    ∀ (k ℓ : ℕ) (h : HGroup G), tildeAut N ℓ h = 1 → h.1 ∈ N.N (ℓ + 1 + k) := by
  intro k
  induction k with
  | zero =>
    intro ℓ h h1
    have hy := congrArg (fun γ ↦ sectionAt N ℓ γ (Sum.inr .y)) h1
    rw [sectionAt_tildeAut_y, sectionAt_one, ← map_one SeqTreeAut.rootedAut] at hy
    have hphi : phiAction N (ℓ + 1) h.1 = 1 :=
      Subtype.ext (SeqTreeAut.rootedAut_injective hy)
    exact (phiAction_eq_one_iff N (ℓ + 1) h.1).mp hphi
  | succ k ih =>
    intro ℓ h h1
    have hx := congrArg (fun γ ↦ sectionAt N ℓ γ (Sum.inr .x)) h1
    rw [sectionAt_tildeAut_x, sectionAt_one] at hx
    have hmem := ih (ℓ + 1) h hx
    rwa [show ℓ + 1 + 1 + k = ℓ + 1 + (k + 1) by omega] at hmem

/-- The homomorphism `tildeAut N ℓ : HGroup G →* SeqTreeAut _` is injective for every `ℓ`. -/
theorem tildeAut_injective {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Function.Injective (tildeAut N ℓ) := by
  rw [injective_iff_map_eq_one]
  intro h h1
  have hz := congrArg (fun γ ↦ sectionAt N ℓ γ (Sum.inr .z)) h1
  rw [sectionAt_tildeAut_z, sectionAt_one, ← map_one SeqTreeAut.rootedAut] at hz
  have hpsi : psiAction N (ℓ + 1) h.2 = 1 :=
    Subtype.ext (SeqTreeAut.rootedAut_injective hz)
  have h2 : h.2 = 1 :=
    (injective_iff_map_eq_one (psiAction N (ℓ + 1))).mp (psiAction_injective N (ℓ + 1)) h.2 hpsi
  have hg : h.1 = 1 := N.eq_one_of_forall_ge (ℓ + 1) fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact tildeAut_eq_one_mem N k ℓ h h1
  exact Prod.ext hg h2

/-- Embedding $\sigma \mapsto \widehat{\sigma}$ of $\mathrm{Alt}(X_{\ell+1})$ into
$\mathrm{Aut}(\mathcal{T}_X^{[\ell]})$. -/
noncomputable def bAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    alternatingGroup (Alphabet N ℓ) →* SeqTreeAut (SeqTreeShift (Alphabet N) ℓ) :=
  (SeqTreeAut.rootedAut (X := SeqTreeShift (Alphabet N) ℓ)).comp
    (alternatingGroup (Alphabet N ℓ)).subtype

theorem bAut_injective {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Function.Injective (bAut N ℓ) :=
  (SeqTreeAut.rootedAut_injective).comp Subtype.coe_injective

@[simp]
theorem firstLevelPerm_bAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ)) :
    (bAut N ℓ σ).firstLevelPerm = (σ : Equiv.Perm (Alphabet N ℓ)) :=
  SeqTreeAut.firstLevelPerm_rootedAut _

@[simp]
theorem sectionAt_bAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ)) (d : Alphabet N ℓ) :
    sectionAt N ℓ (bAut N ℓ σ) d = 1 :=
  sectionAt_rootedAut N ℓ (σ : Equiv.Perm (Alphabet N ℓ)) d

/-- The rooted alternating subgroup $B_\ell := \widehat{\mathrm{Alt}(X_{\ell+1})} \le
\mathrm{Aut}(\mathcal{T}_X^{[\ell]})$. -/
noncomputable def BSubgroup {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Subgroup (SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) :=
  (bAut N ℓ).range

theorem mem_BSubgroup_iff {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} :
    γ ∈ BSubgroup N ℓ ↔ ∃ σ : alternatingGroup (Alphabet N ℓ), bAut N ℓ σ = γ :=
  Iff.rfl

theorem bAut_mem_BSubgroup {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ)) : bAut N ℓ σ ∈ BSubgroup N ℓ :=
  ⟨σ, rfl⟩

noncomputable instance instFiniteBSubgroup {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Finite (BSubgroup N ℓ) := by
  classical
  exact Finite.of_surjective (fun σ : alternatingGroup (Alphabet N ℓ) ↦ (⟨bAut N ℓ σ, ⟨σ, rfl⟩⟩ :
    BSubgroup N ℓ)) (fun ⟨_, σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩)

theorem sectionAt_eq_one_of_mem_BSubgroup {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {b : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hb : b ∈ BSubgroup N ℓ) (d : Alphabet N ℓ) :
    sectionAt N ℓ b d = 1 := by
  obtain ⟨σ, rfl⟩ := hb
  exact sectionAt_bAut N ℓ σ d

theorem isFinitary_of_mem_BSubgroup {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {b : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hb : b ∈ BSubgroup N ℓ) :
    b.IsFinitary := by
  obtain ⟨σ, rfl⟩ := hb
  exact SeqTreeAut.isFinitary_rootedAut _

/-- The image $\widetilde{H}^{[\ell]} \le \mathrm{Aut}(\mathcal{T}_X^{[\ell]})$. -/
noncomputable def tildeGamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Subgroup (SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) :=
  (tildeAut N ℓ).range

/-- The branch subgroup $\Gamma_\ell := \langle \widetilde{H}^{[\ell]}, B_\ell \rangle \le
\mathrm{Aut}(\mathcal{T}_X^{[\ell]})$. -/
noncomputable def Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Subgroup (SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) :=
  tildeGamma N ℓ ⊔ BSubgroup N ℓ

theorem Gamma_eq_closure {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Gamma N ℓ = Subgroup.closure (Set.range (tildeAut N ℓ) ∪ (BSubgroup N ℓ : Set _)) := by
  rw [Gamma, tildeGamma, Subgroup.closure_union]
  simp only [← MonoidHom.coe_range, Subgroup.closure_eq]

theorem tildeAut_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) :
    tildeAut N ℓ h ∈ Gamma N ℓ :=
  Subgroup.mem_sup_left ⟨h, rfl⟩

theorem bAut_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ)) :
    bAut N ℓ σ ∈ Gamma N ℓ :=
  Subgroup.mem_sup_right ⟨σ, rfl⟩

theorem BSubgroup_le_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    BSubgroup N ℓ ≤ Gamma N ℓ :=
  le_sup_right

theorem tildeGamma_le_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    tildeGamma N ℓ ≤ Gamma N ℓ :=
  le_sup_left

theorem sectionAt_tildeAut_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) (d : Alphabet N ℓ) :
    sectionAt N ℓ (tildeAut N ℓ h) d ∈ Gamma N (ℓ + 1) := by
  by_cases hdx : d = Sum.inr .x
  · subst hdx; rw [sectionAt_tildeAut_x]; exact tildeAut_mem_Gamma N (ℓ + 1) h
  · by_cases hdy : d = Sum.inr .y
    · subst hdy; rw [sectionAt_tildeAut_y]
      exact bAut_mem_Gamma N (ℓ + 1) (phiAction N (ℓ + 1) h.1)
    · by_cases hdz : d = Sum.inr .z
      · subst hdz; rw [sectionAt_tildeAut_z]
        exact bAut_mem_Gamma N (ℓ + 1) (psiAction N (ℓ + 1) h.2)
      · rw [sectionAt_tildeAut_other N ℓ h hdx hdy hdz]; exact (Gamma N (ℓ + 1)).one_mem

theorem sectionAt_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hγ : γ ∈ Gamma N ℓ) (d : Alphabet N ℓ) :
    sectionAt N ℓ γ d ∈ Gamma N (ℓ + 1) := by
  rw [Gamma_eq_closure] at hγ
  induction hγ using Subgroup.closure_induction generalizing d with
  | mem x hx =>
    rcases hx with ⟨h, rfl⟩ | hx
    · exact sectionAt_tildeAut_mem_Gamma N ℓ h d
    · rw [sectionAt_eq_one_of_mem_BSubgroup N ℓ hx d]
      exact (Gamma N (ℓ + 1)).one_mem
  | one =>
    rw [sectionAt_one]
    exact (Gamma N (ℓ + 1)).one_mem
  | mul x y _ _ ihx ihy =>
    rw [sectionAt_mul]
    exact (Gamma N (ℓ + 1)).mul_mem (ihx _) (ihy d)
  | inv x _ ih =>
    rw [sectionAt_inv]
    exact (Gamma N (ℓ + 1)).inv_mem (ih _)

theorem firstLevelPerm_mem_alternatingGroup {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hγ : γ ∈ Gamma N ℓ) :
    γ.firstLevelPerm ∈ alternatingGroup (Alphabet N ℓ) := by
  rw [Gamma_eq_closure] at hγ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨h, rfl⟩ | ⟨σ, rfl⟩
    · rw [firstLevelPerm_tildeAut]
      exact (alternatingGroup (Alphabet N ℓ)).one_mem
    · rw [firstLevelPerm_bAut]
      exact σ.2
  | one =>
    rw [SeqTreeAut.firstLevelPerm_one]
    exact (alternatingGroup (Alphabet N ℓ)).one_mem
  | mul x y _ _ ihx ihy =>
    rw [SeqTreeAut.firstLevelPerm_mul]
    exact (alternatingGroup (Alphabet N ℓ)).mul_mem ihx ihy
  | inv x _ ih =>
    rw [SeqTreeAut.firstLevelPerm_inv]
    exact (alternatingGroup (Alphabet N ℓ)).inv_mem ih

theorem rootedAut_firstLevelPerm_mem_BSubgroup {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) {γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hγ : γ ∈ Gamma N ℓ) :
    SeqTreeAut.rootedAut (X := SeqTreeShift (Alphabet N) ℓ) γ.firstLevelPerm ∈ BSubgroup N ℓ :=
  ⟨⟨γ.firstLevelPerm, firstLevelPerm_mem_alternatingGroup N ℓ hγ⟩, rfl⟩

end

end Papers.arxiv_2509_12161
