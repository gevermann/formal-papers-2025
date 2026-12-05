module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.WreathPinnacles

/-!
# Type A Admissible Pinnacle Sets and Ballot Characterization

Ballot characterization `2 * (P.filter (· ≤ p)).card ≤ p.val` of admissible pinnacle sets of
`Equiv.Perm (Fin n)` with explicit witness construction via `Equiv.Perm.ofWord`, proved from first
principles under standard Lean axioms.

## Main declarations

- `IsPeakValSet`, `isPeakValSet_def`, `peakValSet_one`, `empty_isPeakValSet`,
  `isPeakValSet_iff_ballot`.
- `IsAdmissibleTypeAPinnacle`, `isAdmissibleTypeAPinnacle_iff_isPeakValSet`, `ballotFinset`,
  `apsTypeFinset_eq_ballotFinset`, `mem_apsTypeFinset_iff_ballot`,
  `card_le_of_mem_apsFinset_one`, `apsFinset_one_eq_of_le`.

## Source correspondence

Corresponds to the Type $A$ pinnacle foundations cited in `Arxiv.tex`
(`arXiv:2510.03580`, lines 365, 649–652).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup Equiv Equiv.Perm

section PeakValSetCharacterization

/-- A subset `P : Finset (Fin n)` is a peak value set if `P = σ.peakValSet` for some
permutation `σ : Equiv.Perm (Fin n)`. -/
def IsPeakValSet {n : ℕ} (P : Finset (Fin n)) : Prop :=
  ∃ σ : Perm (Fin n), σ.peakValSet = P

theorem isPeakValSet_def {n : ℕ} (P : Finset (Fin n)) :
    IsPeakValSet P ↔ ∃ σ : Perm (Fin n), σ.peakValSet = P := Iff.rfl

/-- The peak value set of the identity permutation on `Fin n` is empty. -/
theorem peakValSet_one (n : ℕ) : (1 : Perm (Fin n)).peakValSet = ∅ := by
  ext v
  simp only [mem_peakValSet_iff, isPeakAt_iff, Perm.one_apply, Finset.notMem_empty, iff_false,
    not_exists, not_and]
  intro i ⟨_, h2, _, hrt⟩ _
  exact absurd hrt (not_lt_of_ge (Fin.le_def.mpr (Nat.le_succ i.val)))

/-- The empty finset is always a peak value set of `Equiv.Perm (Fin n)`. -/
theorem empty_isPeakValSet (n : ℕ) : IsPeakValSet (∅ : Finset (Fin n)) :=
  ⟨1, peakValSet_one n⟩

private lemma adj_lt_of_isPeakAt {n : ℕ} {σ : Perm (Fin n)} {i j : Fin n}
    (hi : σ.IsPeakAt i) (hij : j.val + 1 = i.val ∨ i.val + 1 = j.val) : σ j < σ i := by
  rcases (isPeakAt_iff σ i).mp hi with ⟨_, hi2, hlt_l, hlt_r⟩
  rcases hij with hleft | hright
  · have heq : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) = j :=
      Fin.ext (by dsimp only; omega)
    exact heq ▸ hlt_l
  · have heq : (⟨i.val + 1, hi2⟩ : Fin n) = j := Fin.ext hright
    exact heq ▸ hlt_r

private lemma card_filter_le_of_peakValSet {n : ℕ} (σ : Perm (Fin n)) {p : Fin n}
    (hp : p ∈ σ.peakValSet) : 2 * (σ.peakValSet.filter (· ≤ p)).card ≤ p.val := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ.IsPeakAt i ∧ σ i ≤ p
  have himg : S.image σ = σ.peakValSet.filter (· ≤ p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_peakValSet_iff, S]
    exact ⟨fun ⟨i, ⟨hi, hle⟩, heq⟩ ↦ ⟨⟨i, hi, heq⟩, heq ▸ hle⟩,
      fun ⟨⟨i, hi, heq⟩, hle⟩ ↦ ⟨i, ⟨hi, heq ▸ hle⟩, heq⟩⟩
  have hScard : S.card = (σ.peakValSet.filter (· ≤ p)).card := by
    rw [← himg, Finset.card_image_of_injective _ σ.injective]
  rcases (mem_peakValSet_iff σ p).mp hp with ⟨ip, hip, hσip⟩
  have hipS : ip ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip, le_of_eq hσip⟩
  have hSne : S.Nonempty := ⟨ip, hipS⟩
  have hposS : 1 ≤ S.card := Finset.one_le_card.mpr hSne
  let imax : Fin n := S.max' hSne
  have himaxS : imax ∈ S := Finset.max'_mem S hSne
  rcases (isPeakAt_iff σ imax).mp (Finset.mem_filter.mp himaxS).2.1 with ⟨_, hmax_succ, _, _⟩
  let N : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    ∃ i ∈ S, j.val + 1 = i.val ∨ i.val + 1 = j.val
  let leftNbr : Fin n → Fin n := fun i ↦ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hleft_inj : Set.InjOn leftNbr S := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have h1 : 0 < i₁.val := ((isPeakAt_iff σ i₁).mp (Finset.mem_filter.mp hi₁).2.1).1
    have h2 : 0 < i₂.val := ((isPeakAt_iff σ i₂).mp (Finset.mem_filter.mp hi₂).2.1).1
    have hval := congrArg Fin.val heq
    exact Fin.ext (by dsimp only [leftNbr] at hval; omega)
  have hleft_mem : ∀ i ∈ S, leftNbr i ∈ N := fun i hiS ↦ by
    have h1 : 0 < i.val := ((isPeakAt_iff σ i).mp (Finset.mem_filter.mp hiS).2.1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, Or.inl (by dsimp only [leftNbr]; omega)⟩
  let jmax : Fin n := ⟨imax.val + 1, hmax_succ⟩
  have hjmax_not_mem : jmax ∉ S.image leftNbr := by
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hiS, heq⟩
    have hle := Finset.le_max' S i hiS
    have hval := congrArg Fin.val heq
    dsimp only [leftNbr, jmax] at hval; omega
  have hNcard : S.card + 1 ≤ N.card := by
    calc S.card + 1 = (insert jmax (S.image leftNbr)).card := by
          rw [Finset.card_insert_of_notMem hjmax_not_mem, Finset.card_image_of_injOn hleft_inj]
      _ ≤ N.card := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, imax, himaxS, Or.inr rfl⟩,
             Finset.image_subset_iff.mpr hleft_mem⟩)
  have hdisj : _root_.Disjoint (S.erase ip) N := Finset.disjoint_left.mpr fun j hjS hjN ↦ by
    rcases (Finset.mem_filter.mp hjN).2 with ⟨i, hiS, hij⟩
    exact lt_asymm (adj_lt_of_isPeakAt (Finset.mem_filter.mp hiS).2.1 hij)
      (adj_lt_of_isPeakAt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hjS)).2.1
        (hij.symm))
  let V : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ j < p
  have hSsubV : S.erase ip ⊆ V := fun j hj ↦ by
    rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (Finset.mem_filter.mp hjS).2.2 (hσip ▸ σ.injective.ne hne)⟩
  have hNsubV : N ⊆ V := fun j hj ↦ by
    rcases (Finset.mem_filter.mp hj).2 with ⟨i, hiS, hij⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (adj_lt_of_isPeakAt (Finset.mem_filter.mp hiS).2.1 hij)
        (Finset.mem_filter.mp hiS).2.2⟩
  have hVcard : V.card = p.val := by
    have hVimg : V.image σ = Finset.Iio p := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, V]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ hj,
        fun hv ↦ ⟨σ.symm v, by simpa using hv, σ.apply_symm_apply v⟩⟩
    rw [← Finset.card_image_of_injective V σ.injective, hVimg, Fin.card_Iio]
  have hUnion : (S.erase ip).card + N.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hSsubV hNsubV)
  have hErase : (S.erase ip).card = S.card - 1 := Finset.card_erase_of_mem hipS
  rw [← hScard]
  omega

private lemma card_filter_le_orderEmbOfFin {n : ℕ} (P : Finset (Fin n)) (r : Fin P.card) :
    (P.filter (· ≤ P.orderEmbOfFin rfl r)).card = r.val + 1 := by
  let e := P.orderEmbOfFin rfl
  have himg : P.filter (· ≤ e r) = (Finset.Iic r).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨hxP, hxe⟩
      have hxr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxP
      rcases hxr with ⟨j, rfl⟩
      exact ⟨j, e.le_iff_le.mp hxe, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem P rfl j, e.le_iff_le.mpr hj⟩
  rw [himg, Finset.card_image_of_injective _ e.injective, Fin.card_Iic]

private lemma card_filter_lt_orderEmbOfFin {n : ℕ} (P : Finset (Fin n)) (r : Fin P.card) :
    (P.filter (· < P.orderEmbOfFin rfl r)).card = r.val := by
  let e := P.orderEmbOfFin rfl
  have himg : P.filter (· < e r) = (Finset.Iio r).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hxP, hxe⟩
      have hxr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxP
      rcases hxr with ⟨j, rfl⟩
      exact ⟨j, e.lt_iff_lt.mp hxe, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem P rfl j, e.lt_iff_lt.mpr hj⟩
  rw [himg, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

private def witnessFun {n k m : ℕ} (hk : k + m = n) (h2k : 2 * k + 1 ≤ n)
    (pEmb : Fin k ↪o Fin n) (vEmb : Fin m ↪o Fin n) (i : Fin n) : Fin n :=
  if hi : i.val < 2 * k then
    if hp : i.val % 2 = 0 then vEmb ⟨i.val / 2, by omega⟩ else pEmb ⟨i.val / 2, by omega⟩
  else vEmb ⟨i.val - k, by omega⟩

private lemma witnessFun_odd {n k m : ℕ} (hk : k + m = n) (h2k : 2 * k + 1 ≤ n)
    (pEmb : Fin k ↪o Fin n) (vEmb : Fin m ↪o Fin n) (i : Fin n) {r : ℕ}
    (hr : r < k) (hi : i.val = 2 * r + 1) :
    witnessFun hk h2k pEmb vEmb i = pEmb ⟨r, hr⟩ := by
  have hlt : i.val < 2 * k := by omega
  have hmod : i.val % 2 ≠ 0 := by omega
  simp only [witnessFun, hlt, dite_true, hmod, dite_false]
  congr 1; ext; dsimp only; omega

private lemma witnessFun_even {n k m : ℕ} (hk : k + m = n) (h2k : 2 * k + 1 ≤ n)
    (pEmb : Fin k ↪o Fin n) (vEmb : Fin m ↪o Fin n) (i : Fin n) {r : ℕ}
    (hr : r ≤ k) (hi : i.val = 2 * r) :
    witnessFun hk h2k pEmb vEmb i = vEmb ⟨r, by omega⟩ := by
  by_cases hlt : i.val < 2 * k
  · have hmod : i.val % 2 = 0 := by omega
    simp only [witnessFun, hlt, dite_true, hmod]
    congr 1; ext; dsimp only; omega
  · have hreq : r = k := by omega
    simp only [witnessFun, hlt, dite_false]
    congr 1; ext; dsimp only; omega

private lemma witnessFun_tail {n k m : ℕ} (hk : k + m = n) (h2k : 2 * k + 1 ≤ n)
    (pEmb : Fin k ↪o Fin n) (vEmb : Fin m ↪o Fin n) (i : Fin n) (hi : 2 * k ≤ i.val) :
    witnessFun hk h2k pEmb vEmb i = vEmb ⟨i.val - k, by omega⟩ := by
  have hnot : ¬ i.val < 2 * k := by omega
  simp only [witnessFun, hnot, dite_false]

private lemma witnessFun_injective {n k m : ℕ} {P : Finset (Fin n)} (hk : k + m = n)
    (h2k : 2 * k + 1 ≤ n) {pEmb : Fin k ↪o Fin n} {vEmb : Fin m ↪o Fin n}
    (hpMem : ∀ j, pEmb j ∈ P) (hvMem : ∀ j, vEmb j ∉ P) :
    Function.Injective (witnessFun hk h2k pEmb vEmb) := by
  have hmem : ∀ i : Fin n,
      witnessFun hk h2k pEmb vEmb i ∈ P ↔ i.val < 2 * k ∧ i.val % 2 = 1 := fun i ↦ by
    by_cases hi : i.val < 2 * k
    · by_cases he : i.val % 2 = 0
      · rw [witnessFun_even hk h2k pEmb vEmb i (r := i.val / 2) (by omega) (by omega)]
        exact ⟨fun h ↦ absurd h (hvMem _), fun ⟨_, h1⟩ ↦ by omega⟩
      · rw [witnessFun_odd hk h2k pEmb vEmb i (r := i.val / 2) (by omega) (by omega)]
        exact ⟨fun _ ↦ ⟨hi, by omega⟩, fun _ ↦ hpMem _⟩
    · rw [witnessFun_tail hk h2k pEmb vEmb i (by omega)]
      exact ⟨fun h ↦ absurd h (hvMem _), fun ⟨hlt, _⟩ ↦ absurd hlt hi⟩
  have hnonpeak : ∀ x : Fin n, ¬ (x.val < 2 * k ∧ x.val % 2 = 1) →
      ∃ (t : ℕ) (ht : t < m), witnessFun hk h2k pEmb vEmb x = vEmb ⟨t, ht⟩ ∧
        (x.val < 2 * k → x.val = 2 * t ∧ t < k) ∧ (2 * k ≤ x.val → t = x.val - k ∧ k ≤ t) :=
    fun x hx ↦ by
      by_cases hlt : x.val < 2 * k
      · exact ⟨x.val / 2, by omega,
          witnessFun_even hk h2k pEmb vEmb x (r := x.val / 2) (by omega) (by omega),
          fun _ ↦ ⟨by omega, by omega⟩, fun hge ↦ absurd hlt (not_lt_of_ge hge)⟩
      · exact ⟨x.val - k, by omega, witnessFun_tail hk h2k pEmb vEmb x (by omega),
          fun hlt' ↦ absurd hlt' hlt, fun _ ↦ ⟨rfl, by omega⟩⟩
  intro i j heq
  by_cases hiP : i.val < 2 * k ∧ i.val % 2 = 1
  · have hjP : j.val < 2 * k ∧ j.val % 2 = 1 := by rw [← hmem j, ← heq, hmem i]; exact hiP
    rw [witnessFun_odd hk h2k pEmb vEmb i (r := i.val / 2) (by omega) (by omega),
      witnessFun_odd hk h2k pEmb vEmb j (r := j.val / 2) (by omega) (by omega)] at heq
    have hidx := congrArg Fin.val (pEmb.injective heq); dsimp only at hidx
    exact Fin.ext (by omega)
  · have hjnot : ¬ (j.val < 2 * k ∧ j.val % 2 = 1) :=
      fun hjP ↦ hiP ((hmem i).mp (by rw [heq]; exact (hmem j).mpr hjP))
    rcases hnonpeak i hiP with ⟨ti, hti, hfi, hi1, hi2⟩
    rcases hnonpeak j hjnot with ⟨tj, htj, hfj, hj1, hj2⟩
    rw [hfi, hfj] at heq
    have hteq : ti = tj := congrArg Fin.val (vEmb.injective heq)
    by_cases hli : i.val < 2 * k <;> by_cases hlj : j.val < 2 * k
    · rcases hi1 hli with ⟨_, _⟩; rcases hj1 hlj with ⟨_, _⟩; exact Fin.ext (by omega)
    · rcases hi1 hli with ⟨_, _⟩; rcases hj2 (by omega) with ⟨_, _⟩; omega
    · rcases hi2 (by omega) with ⟨_, _⟩; rcases hj1 hlj with ⟨_, _⟩; omega
    · rcases hi2 (by omega) with ⟨_, _⟩; rcases hj2 (by omega) with ⟨_, _⟩
      exact Fin.ext (by omega)

private lemma exists_perm_peakValSet_eq_of_ballot {n : ℕ} (P : Finset (Fin n))
    (hballot : ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val) :
    ∃ σ : Perm (Fin n), σ.peakValSet = P := by
  classical
  by_cases hne0 : P = ∅
  · subst hne0; exact ⟨1, peakValSet_one n⟩
  have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne0
  let k : ℕ := P.card
  let m : ℕ := Pᶜ.card
  have hkm : k + m = n := by simp [k, m, Fintype.card_fin]
  have h2k_le : 2 * k + 1 ≤ n := by
    let pmax := P.max' hne
    have hfilt : P.filter (· ≤ pmax) = P :=
      Finset.filter_eq_self.mpr fun q hq ↦ Finset.le_max' P q hq
    have hbound := hballot pmax (Finset.max'_mem P hne)
    rw [hfilt] at hbound
    have hpmax_lt : pmax.val < n := pmax.isLt
    change 2 * k ≤ pmax.val at hbound; omega
  let pEmb : Fin k ↪o Fin n := P.orderEmbOfFin rfl
  let vEmb : Fin m ↪o Fin n := Pᶜ.orderEmbOfFin rfl
  let f : Fin n → Fin n := witnessFun hkm h2k_le pEmb vEmb
  have hf_inj : Function.Injective f :=
    witnessFun_injective hkm h2k_le (fun j ↦ Finset.orderEmbOfFin_mem P rfl j)
      (fun j ↦ Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Pᶜ rfl j))
  let w : List (Fin n) := List.ofFn f
  have hw_perm : w.Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hf_inj) (List.nodup_finRange n)).mpr
      fun x ↦ ?_
    simp only [List.mem_finRange, iff_true, List.mem_ofFn]
    exact Finite.injective_iff_surjective.mp hf_inj x
  let σ : Perm (Fin n) := ofWord w hw_perm
  have hσ_apply : ∀ i : Fin n, σ i = f i := fun i ↦ by rw [ofWord_apply]; simp [w]
  have hf_odd : ∀ (i : Fin n) {r : ℕ} (hr : r < k), i.val = 2 * r + 1 → f i = pEmb ⟨r, hr⟩ :=
    fun i _ hr hi ↦ witnessFun_odd hkm h2k_le pEmb vEmb i hr hi
  have hf_even : ∀ (i : Fin n) {r : ℕ} (hr : r ≤ k),
      i.val = 2 * r → f i = vEmb ⟨r, by omega⟩ :=
    fun i _ hr hi ↦ witnessFun_even hkm h2k_le pEmb vEmb i hr hi
  have hf_tail : ∀ i : Fin n, 2 * k ≤ i.val → f i = vEmb ⟨i.val - k, by omega⟩ :=
    fun i hi ↦ witnessFun_tail hkm h2k_le pEmb vEmb i hi
  have hgap : ∀ r : ℕ, ∀ hr : r < k, vEmb ⟨r + 1, by omega⟩ < pEmb ⟨r, hr⟩ := fun r hr ↦ by
    let p : Fin n := pEmb ⟨r, hr⟩
    have hle_card : (P.filter (· ≤ p)).card = r + 1 := card_filter_le_orderEmbOfFin P ⟨r, hr⟩
    have hlt_card : (P.filter (· < p)).card = r := card_filter_lt_orderEmbOfFin P ⟨r, hr⟩
    have hballot_r : 2 * r + 2 ≤ p.val := by
      have hb := hballot p (Finset.orderEmbOfFin_mem P rfl ⟨r, hr⟩); rw [hle_card] at hb; omega
    have hsplit : (P.filter (· < p)).card + (Pᶜ.filter (· < p)).card = p.val := by
      have hdisj : _root_.Disjoint (P.filter (· < p)) (Pᶜ.filter (· < p)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1) (Finset.mem_filter.mp hx1).1
      have hunion : P.filter (· < p) ∪ Pᶜ.filter (· < p) = Finset.Iio p := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Fin.card_Iio]
    have hcompl_card : r + 2 ≤ (Pᶜ.filter (· < p)).card := by omega
    by_contra hnot
    have hle : p ≤ vEmb ⟨r + 1, by omega⟩ := le_of_not_gt hnot
    have hsub : Pᶜ.filter (· < p) ⊆
        (Finset.Iio (⟨r + 1, by omega⟩ : Fin m)).image vEmb := fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hyc, hyp⟩
      have hyr : y ∈ Set.range vEmb := by rw [Finset.range_orderEmbOfFin]; exact hyc
      rcases hyr with ⟨j, rfl⟩
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_Iio.mpr (vEmb.lt_iff_lt.mp (lt_of_lt_of_le hyp hle)), rfl⟩
    have hle_card' : (Pᶜ.filter (· < p)).card ≤ r + 1 := by
      calc (Pᶜ.filter (· < p)).card
          ≤ ((Finset.Iio (⟨r + 1, by omega⟩ : Fin m)).image vEmb).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Iio (⟨r + 1, by omega⟩ : Fin m)).card := Finset.card_image_le
        _ = r + 1 := Fin.card_Iio _
    omega
  have hisPeak : ∀ i : Fin n, σ.IsPeakAt i ↔ i.val < 2 * k ∧ i.val % 2 = 1 := by
    intro i
    constructor
    · intro hi
      rcases (isPeakAt_iff σ i).mp hi with ⟨h1, h2, hlt_l, hlt_r⟩
      rw [hσ_apply, hσ_apply] at hlt_l hlt_r
      by_contra hnot
      by_cases hi_lt : i.val < 2 * k
      · let r : ℕ := i.val / 2 - 1; have hr_lt : r < k := by omega
        rw [hf_odd _ hr_lt (by dsimp only [r]; omega),
          hf_even i (r := r + 1) (by omega) (by dsimp only [r]; omega)] at hlt_l
        exact lt_asymm hlt_l (hgap r hr_lt)
      · by_cases hi_eq2k : i.val = 2 * k
        · have hkpos : 0 < k := Finset.card_pos.mpr hne
          let r : ℕ := k - 1; have hr_lt : r < k := by omega
          rw [hf_odd _ hr_lt (by dsimp only [r]; omega), hf_even i le_rfl hi_eq2k] at hlt_l
          have heq1 : (⟨r + 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp only [r]; omega)
          exact lt_asymm hlt_l (heq1 ▸ hgap r hr_lt)
        · rw [hf_tail _ (by dsimp only; omega), hf_tail i (by omega)] at hlt_r
          have hlt_sub : i.val - k < i.val + 1 - k := by omega
          exact lt_asymm hlt_r (vEmb.lt_iff_lt.mpr (Fin.lt_def.mpr hlt_sub))
    · rintro ⟨hi_lt, hi_odd⟩
      let r : ℕ := i.val / 2; have hr_lt : r < k := by omega
      refine (isPeakAt_iff σ i).mpr ⟨by omega, by omega, ?_, ?_⟩
      · rw [hσ_apply, hσ_apply, hf_even _ (le_of_lt hr_lt) (by dsimp only [r]; omega),
          hf_odd i hr_lt (by dsimp only [r]; omega)]
        have hv_lt : vEmb ⟨r, by omega⟩ < vEmb ⟨r + 1, by omega⟩ :=
          vEmb.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self r))
        exact lt_trans hv_lt (hgap r hr_lt)
      · rw [hσ_apply, hσ_apply, hf_even _ (r := r + 1) (by omega) (by dsimp only [r]; omega),
          hf_odd i hr_lt (by dsimp only [r]; omega)]
        exact hgap r hr_lt
  refine ⟨σ, ?_⟩
  ext v
  rw [mem_peakValSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (hisPeak i).mp hi with ⟨hlt, hmod⟩
    rw [hσ_apply, hf_odd i (r := i.val / 2) (by omega) (by omega)]
    exact Finset.orderEmbOfFin_mem P rfl _
  · intro hvP
    have hvr : v ∈ Set.range pEmb := by rw [Finset.range_orderEmbOfFin]; exact hvP
    rcases hvr with ⟨r, rfl⟩
    have hi_lt : 2 * r.val + 1 < n := by have := r.isLt; omega
    refine ⟨⟨2 * r.val + 1, hi_lt⟩,
      (hisPeak _).mpr ⟨by dsimp only; have := r.isLt; omega, by dsimp only; omega⟩, ?_⟩
    rw [hσ_apply, hf_odd _ r.isLt rfl]

/-- **Ballot characterization of Type $A$ peak value sets**: a subset `P : Finset (Fin n)` is
realized as `σ.peakValSet` for some permutation `σ : Equiv.Perm (Fin n)` iff
`2 * (P.filter (· ≤ p)).card ≤ p.val` for every `p ∈ P`. -/
theorem isPeakValSet_iff_ballot {n : ℕ} (P : Finset (Fin n)) :
    IsPeakValSet P ↔ ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val := by
  refine ⟨?_, exists_perm_peakValSet_eq_of_ballot P⟩
  rintro ⟨σ, rfl⟩ p hp
  exact card_filter_le_of_peakValSet σ hp

/-- Computable decidability of `IsPeakValSet`. -/
instance instDecidablePredIsPeakValSet (n : ℕ) : DecidablePred (IsPeakValSet (n := n)) :=
  fun P ↦ decidable_of_iff' _ (isPeakValSet_iff_ballot P)

end PeakValSetCharacterization

section BallotCharacterization

/-- Ballot/prefix admissibility predicate on `Finset (Fin n)` for Type $A$ pinnacles:
for each `p ∈ P`, at least `2 * (P.filter (· ≤ p)).card` elements of `Fin n` precede `p`. -/
def IsAdmissibleTypeAPinnacle (n : ℕ) (P : Finset (Fin n)) : Prop :=
  ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val

theorem isAdmissibleTypeAPinnacle_def (n : ℕ) (P : Finset (Fin n)) :
    IsAdmissibleTypeAPinnacle n P ↔ ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val := Iff.rfl

/-- Computable decidability of `IsAdmissibleTypeAPinnacle n`. -/
instance instDecidablePredIsAdmissibleTypeAPinnacle (n : ℕ) :
    DecidablePred (IsAdmissibleTypeAPinnacle n) :=
  fun P ↦ inferInstanceAs (Decidable (∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val))

@[simp] theorem isAdmissibleTypeAPinnacle_empty (n : ℕ) : IsAdmissibleTypeAPinnacle n ∅ := by
  intro p hp; simp at hp

/-- Strict-prefix reformulation of `IsAdmissibleTypeAPinnacle`:
`2 * (P.filter (· < p)).card + 2 ≤ p.val` for every `p ∈ P`. -/
theorem isAdmissibleTypeAPinnacle_iff_filter_lt {n : ℕ} (P : Finset (Fin n)) :
    IsAdmissibleTypeAPinnacle n P ↔ ∀ p ∈ P, 2 * (P.filter (· < p)).card + 2 ≤ p.val := by
  rw [isAdmissibleTypeAPinnacle_def]
  refine forall₂_congr fun p hp ↦ ?_
  have hsplit : P.filter (· ≤ p) = insert p (P.filter (· < p)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqp⟩
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hlt⟩
    · rintro (rfl | ⟨hq, hlt⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hq, le_of_lt hlt⟩
  have hnot : p ∉ P.filter (· < p) := by simp
  rw [hsplit, Finset.card_insert_of_notMem hnot]
  omega

/-- Sorted-index reformulation of `IsAdmissibleTypeAPinnacle`:
`2 * i.val + 2 ≤ (P.orderEmbOfFin rfl i).val` for every `i : Fin P.card`. -/
theorem isAdmissibleTypeAPinnacle_iff_orderEmbOfFin {n : ℕ} (P : Finset (Fin n)) :
    IsAdmissibleTypeAPinnacle n P ↔
      ∀ i : Fin P.card, 2 * i.val + 2 ≤ (P.orderEmbOfFin rfl i).val := by
  rw [isAdmissibleTypeAPinnacle_def]
  let e := P.orderEmbOfFin rfl
  constructor
  · intro h i
    have hi := h (e i) (Finset.orderEmbOfFin_mem P rfl i)
    rw [card_filter_le_orderEmbOfFin] at hi; omega
  · intro h p hp
    have hpr : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    rcases hpr with ⟨i, rfl⟩
    have hi := h i
    rw [card_filter_le_orderEmbOfFin]; omega

/-- Twice the cardinality of a Type $A$ admissible pinnacle set on `Fin n` is at most `n - 1`
when `0 < n`. -/
theorem two_mul_card_le_of_isAdmissibleTypeAPinnacle {n : ℕ} (hn : 0 < n)
    {P : Finset (Fin n)} (hP : IsAdmissibleTypeAPinnacle n P) : 2 * P.card ≤ n - 1 := by
  by_cases hne : P.Nonempty
  · let pmax := P.max' hne
    have hfilt : P.filter (· ≤ pmax) = P :=
      Finset.filter_eq_self.mpr fun q hq ↦ Finset.le_max' P q hq
    have hb := (isAdmissibleTypeAPinnacle_def n P).mp hP pmax (Finset.max'_mem P hne)
    rw [hfilt] at hb
    have hlt : pmax.val < n := pmax.isLt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Any Type $A$ admissible pinnacle set on `Fin n` has cardinality at most `(n - 1) / 2` when
`0 < n`. -/
theorem card_le_half_of_isAdmissibleTypeAPinnacle {n : ℕ} (hn : 0 < n)
    {P : Finset (Fin n)} (hP : IsAdmissibleTypeAPinnacle n P) : P.card ≤ (n - 1) / 2 := by
  have h2 := two_mul_card_le_of_isAdmissibleTypeAPinnacle hn hP; omega

/-- Equivalence between the ballot condition `IsAdmissibleTypeAPinnacle n P` and realizability
`IsPeakValSet P`. -/
theorem isAdmissibleTypeAPinnacle_iff_isPeakValSet {n : ℕ} (P : Finset (Fin n)) :
    IsAdmissibleTypeAPinnacle n P ↔ IsPeakValSet P :=
  (isPeakValSet_iff_ballot P).symm

/-- The finset of ballot-admissible Type $A$ pinnacle subsets of `Fin n` of size at most `d`. -/
def ballotFinset (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun P : Finset (Fin n) ↦ P.card ≤ d ∧ IsAdmissibleTypeAPinnacle n P

theorem ballotFinset_def (n d : ℕ) :
    ballotFinset n d =
      Finset.univ.filter fun P : Finset (Fin n) ↦
        P.card ≤ d ∧ IsAdmissibleTypeAPinnacle n P := rfl

@[simp, grind =] theorem mem_ballotFinset_iff {n d : ℕ} {P : Finset (Fin n)} :
    P ∈ ballotFinset n d ↔ P.card ≤ d ∧ IsAdmissibleTypeAPinnacle n P := by
  simp [ballotFinset_def]

/-- `apsTypeFinset n d` equals `ballotFinset n d`. -/
theorem apsTypeFinset_eq_ballotFinset (n d : ℕ) : apsTypeFinset n d = ballotFinset n d := by
  ext P
  rw [mem_apsTypeFinset_iff, mem_ballotFinset_iff, and_congr_right_iff]
  intro _
  exact (isPeakValSet_iff_ballot P).trans (isAdmissibleTypeAPinnacle_def n P).symm

/-- Ballot characterization of `apsTypeFinset n d`:
`P ∈ apsTypeFinset n d ↔ P.card ≤ d ∧ ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val`. -/
theorem mem_apsTypeFinset_iff_ballot {n d : ℕ} {P : Finset (Fin n)} :
    P ∈ apsTypeFinset n d ↔ P.card ≤ d ∧ ∀ p ∈ P, 2 * (P.filter (· ≤ p)).card ≤ p.val := by
  rw [apsTypeFinset_eq_ballotFinset, mem_ballotFinset_iff, isAdmissibleTypeAPinnacle_def]

/-- Sorted-index characterization of `apsTypeFinset n d`:
`P ∈ apsTypeFinset n d` iff `P.card ≤ d` and `2 * i.val + 2 ≤ (P.orderEmbOfFin rfl i).val` for
every `i : Fin P.card`. -/
theorem mem_apsTypeFinset_iff_orderEmbOfFin {n d : ℕ} {P : Finset (Fin n)} :
    P ∈ apsTypeFinset n d ↔
      P.card ≤ d ∧ ∀ i : Fin P.card, 2 * i.val + 2 ≤ (P.orderEmbOfFin rfl i).val := by
  rw [apsTypeFinset_eq_ballotFinset, mem_ballotFinset_iff,
    isAdmissibleTypeAPinnacle_iff_orderEmbOfFin]

/-- Every set in `apsTypeFinset n d` has cardinality at most `(n - 1) / 2` when `0 < n`. -/
theorem card_le_of_mem_apsTypeFinset {n d : ℕ} (hn : 0 < n) {P : Finset (Fin n)}
    (hP : P ∈ apsTypeFinset n d) : P.card ≤ (n - 1) / 2 := by
  rw [apsTypeFinset_eq_ballotFinset, mem_ballotFinset_iff] at hP
  exact card_le_half_of_isAdmissibleTypeAPinnacle hn hP.2

/-- Stabilization of `apsTypeFinset n d` for `(n - 1) / 2 ≤ d`. -/
theorem apsTypeFinset_eq_of_le {n d : ℕ} (hn : 0 < n) (hd : (n - 1) / 2 ≤ d) :
    apsTypeFinset n d = apsTypeFinset n ((n - 1) / 2) := by
  ext P
  rw [mem_apsTypeFinset_iff_ballot, mem_apsTypeFinset_iff_ballot]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨card_le_half_of_isAdmissibleTypeAPinnacle hn h, h⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc.trans hd, h⟩⟩

/-- Bridge equating `σ.peakValSet` under `finOrderIsoWreathElemOne` with the wreath pinnacle
set at `m = 1`. -/
theorem peakValSet_map_finOrderIso_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finset (WreathElem 1 n)) :
    σ.peakValSet = P.map (finOrderIsoWreathElemOne n).symm.toEquiv.toEmbedding ↔
      EquivariantWreathPerm.pin Nat.one_pos (permMulEquivEquivariantWreathPermOne n σ) = P := by
  constructor
  · intro hσ
    ext z
    have hz_eq : z =
        WreathElem.baseElem Nat.one_pos ((finOrderIsoWreathElemOne n).symm z).rev := by
      rw [← finOrderIsoWreathElemOne_apply, (finOrderIsoWreathElemOne n).apply_symm_apply]
    nth_rw 1 [hz_eq]
    rw [pin_permMulEquivOne_eq_peakValSet, hσ, Finset.mem_map]
    refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at heq
    exact ((finOrderIsoWreathElemOne n).symm.injective heq) ▸ hw
  · intro hP
    ext y
    rw [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    have hmem : y ∈ σ.peakValSet ↔ finOrderIsoWreathElemOne n y ∈ P := by
      rw [finOrderIsoWreathElemOne_apply, ← hP]
      exact (pin_permMulEquivOne_eq_peakValSet σ y).symm
    rw [hmem]
    exact ⟨fun hy ↦ ⟨finOrderIsoWreathElemOne n y, hy,
        (finOrderIsoWreathElemOne n).symm_apply_apply y⟩,
      fun ⟨z, hz, heq⟩ ↦ by rwa [← heq, (finOrderIsoWreathElemOne n).apply_symm_apply]⟩

/-- Every set in `apsFinset 1 n d` has cardinality at most `(n - 1) / 2` when `0 < n`. -/
theorem card_le_of_mem_apsFinset_one {n d : ℕ} (hn : 0 < n) {P : Finset (WreathElem 1 n)}
    (hP : P ∈ apsFinset 1 n d) : P.card ≤ (n - 1) / 2 := by
  rcases mem_apsFinset_iff.mp hP with ⟨_, _, w, hw⟩
  let σ : Equiv.Perm (Fin n) := (permMulEquivEquivariantWreathPermOne n).symm w
  have hw' :
      EquivariantWreathPerm.pin Nat.one_pos (permMulEquivEquivariantWreathPermOne n σ) = P := by
    simpa [σ] using hw
  let Q : Finset (Fin n) := P.map (finOrderIsoWreathElemOne n).symm.toEquiv.toEmbedding
  have hQmem : Q ∈ apsTypeFinset n P.card :=
    mem_apsTypeFinset_iff.mpr ⟨by simp [Q], σ, (peakValSet_map_finOrderIso_iff σ P).mpr hw'⟩
  simpa [Q] using card_le_of_mem_apsTypeFinset hn hQmem

/-- Stabilization of `apsFinset 1 n d` for `(n - 1) / 2 ≤ d`. -/
theorem apsFinset_one_eq_of_le {n d : ℕ} (hn : 0 < n) (hd : (n - 1) / 2 ≤ d) :
    apsFinset 1 n d = apsFinset 1 n ((n - 1) / 2) := by
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ apsFinset_mono hd hP⟩
  rcases mem_apsFinset_iff.mp hP with ⟨hm, _, w, hw⟩
  exact mem_apsFinset_iff.mpr ⟨hm, card_le_of_mem_apsFinset_one hn hP, w, hw⟩

end BallotCharacterization

end Papers.arxiv_2510_03580
