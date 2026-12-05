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

public import Papers.arxiv_2506_23148.Defs

/-!
# Explicit Mesh-Occurrence Characterizations and Unique-Swap Equidistribution

Develops coordinate-level occurrence predicates `IsOcc12`, `IsOcc21`, `IsOcc123`, and `IsOcc132`
for `(12, S)`, `(21, S)`, `(123, R)`, and `(132, R)` on `Equiv.Perm (Fin n)`, proves their exact
bijections with `Equiv.Perm.meshCount`, establishes universal transposition duality under
`π ↦ π * Equiv.swap u v`, and derives the general at-most-one-occurrence joint-equidistribution
criterion used across Sections 2, 3, 4, 5, and 6 of `arXiv:2506.23148`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Coordinate box function and explicit rank formulas -/

/-- Mesh box coordinates `(x, y)` of an index `t : Fin n` relative to a subset `A` of pattern
positions in `π : Equiv.Perm (Fin n)`. -/
def boxCoord {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (t : Fin n) : ℕ × ℕ :=
  (#{s ∈ A | s < t}, #{s ∈ A | π s < π t})

theorem boxCoord_def {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (t : Fin n) :
    boxCoord A π t = (#{s ∈ A | s < t}, #{s ∈ A | π s < π t}) := by
  rfl

theorem boxCoord_fst_le_card {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (t : Fin n) :
    (boxCoord A π t).1 ≤ A.card := by
  exact Finset.card_filter_le _ _

theorem boxCoord_snd_le_card {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (t : Fin n) :
    (boxCoord A π t).2 ≤ A.card := by
  exact Finset.card_filter_le _ _

theorem card_pair_lt {α : Type*} [LinearOrder α] {u v t : α} (huv : u < v) :
    #{s ∈ ({u, v} : Finset α) | s < t} =
      if t ≤ u then 0 else if t ≤ v then 1 else 2 := by
  have hne : u ≠ v := ne_of_lt huv
  split_ifs with h1 h2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact not_lt_of_ge h1
    · exact not_lt_of_ge (h1.trans huv.le)
  · have htu : u < t := lt_of_not_ge h1
    have heq : ({u, v} : Finset α).filter (· < t) = {u} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ rfl | rfl, hst⟩
        · rfl
        · exact absurd hst (not_lt_of_ge h2)
      · rintro rfl
        exact ⟨Or.inl rfl, htu⟩
    rw [heq, Finset.card_singleton]
  · have htu : u < t := lt_of_not_ge h1
    have htv : v < t := lt_of_not_ge h2
    have heq : ({u, v} : Finset α).filter (· < t) = {u, v} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [heq, Finset.card_pair hne]

theorem card_triple_lt {α : Type*} [LinearOrder α] {a b c t : α} (hab : a < b) (hbc : b < c) :
    #{s ∈ ({a, b, c} : Finset α) | s < t} =
      if t ≤ a then 0 else if t ≤ b then 1 else if t ≤ c then 2 else 3 := by
  have hac : a < c := hab.trans hbc
  split_ifs with h1 h2 h3
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact not_lt_of_ge h1
    · exact not_lt_of_ge (h1.trans hab.le)
    · exact not_lt_of_ge (h1.trans hac.le)
  · have hta : a < t := lt_of_not_ge h1
    have heq : ({a, b, c} : Finset α).filter (· < t) = {a} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hst⟩
        · rfl
        · exact absurd hst (not_lt_of_ge h2)
        · exact absurd hst (not_lt_of_ge (h2.trans hbc.le))
      · rintro rfl
        exact ⟨Or.inl rfl, hta⟩
    rw [heq, Finset.card_singleton]
  · have hta : a < t := lt_of_not_ge h1
    have htb : b < t := lt_of_not_ge h2
    have heq : ({a, b, c} : Finset α).filter (· < t) = {a, b} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hst⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hst (not_lt_of_ge h3)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hta⟩
        · exact ⟨Or.inr (Or.inl rfl), htb⟩
    rw [heq, Finset.card_pair (ne_of_lt hab)]
  · have hta : a < t := lt_of_not_ge h1
    have htb : b < t := lt_of_not_ge h2
    have htc : c < t := lt_of_not_ge h3
    have heq : ({a, b, c} : Finset α).filter (· < t) = {a, b, c} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> assumption⟩⟩
    have hcard : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
      simp [ne_of_lt hab, ne_of_lt hac]
    rw [heq, hcard]

theorem boxCoord_pair {n : ℕ} {u v t : Fin n} (π : Equiv.Perm (Fin n)) (huv : u < v) :
    boxCoord {u, v} π t =
      (if t ≤ u then 0 else if t ≤ v then 1 else 2,
       if π t ≤ min (π u) (π v) then 0 else if π t ≤ max (π u) (π v) then 1 else 2) := by
  have hne_val : π u ≠ π v := fun h ↦ ne_of_lt huv (π.injective h)
  have hmin_lt_max : min (π u) (π v) < max (π u) (π v) := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  have hset : ({u, v} : Finset (Fin n)).image π = {min (π u) (π v), max (π u) (π v)} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    rcases le_total (π u) (π v) with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle]
      exact ⟨fun ⟨s, hs, hsy⟩ ↦ by rcases hs with rfl | rfl <;> simp [← hsy],
        fun hy ↦ by rcases hy with rfl | rfl; exacts [⟨u, Or.inl rfl, rfl⟩, ⟨v, Or.inr rfl, rfl⟩]⟩
    · simp only [min_eq_right hle, max_eq_left hle]
      exact ⟨fun ⟨s, hs, hsy⟩ ↦ by rcases hs with rfl | rfl <;> simp [← hsy],
        fun hy ↦ by rcases hy with rfl | rfl; exacts [⟨v, Or.inr rfl, rfl⟩, ⟨u, Or.inl rfl, rfl⟩]⟩
  have hsnd : #{s ∈ ({u, v} : Finset (Fin n)) | π s < π t} =
      #{y ∈ ({min (π u) (π v), max (π u) (π v)} : Finset (Fin n)) | y < π t} := by
    rw [← hset, Finset.filter_image, Finset.card_image_of_injective _ π.injective]
  rw [boxCoord_def, card_pair_lt huv, hsnd, card_pair_lt hmin_lt_max]

theorem boxCoord_triple {n : ℕ} {i u v t : Fin n} (π : Equiv.Perm (Fin n))
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v)) :
    boxCoord {i, u, v} π t =
      (if t ≤ i then 0 else if t ≤ u then 1 else if t ≤ v then 2 else 3,
       if π t ≤ π i then 0 else if π t ≤ min (π u) (π v) then 1
       else if π t ≤ max (π u) (π v) then 2 else 3) := by
  have hne_val : π u ≠ π v := fun h ↦ ne_of_lt huv (π.injective h)
  have hmin_lt_max : min (π u) (π v) < max (π u) (π v) := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  have hset : ({i, u, v} : Finset (Fin n)).image π =
      {π i, min (π u) (π v), max (π u) (π v)} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    rcases le_total (π u) (π v) with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle]
      constructor
      · rintro ⟨s, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨u, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨v, Or.inr (Or.inr rfl), rfl⟩
    · simp only [min_eq_right hle, max_eq_left hle]
      constructor
      · rintro ⟨s, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨v, Or.inr (Or.inr rfl), rfl⟩
        · exact ⟨u, Or.inr (Or.inl rfl), rfl⟩
  have hsnd : #{s ∈ ({i, u, v} : Finset (Fin n)) | π s < π t} =
      #{y ∈ ({π i, min (π u) (π v), max (π u) (π v)} : Finset (Fin n)) | y < π t} := by
    rw [← hset, Finset.filter_image, Finset.card_image_of_injective _ π.injective]
  rw [boxCoord_def, card_triple_lt hiu huv, hsnd, card_triple_lt hπ hmin_lt_max]

/-! ### Explicit occurrence predicates and bijections with `meshOccCount` -/

/-- Coordinate-level occurrence predicate for `(12, S)` at `(u, v)` in `π`. -/
def IsOcc12 {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  u < v ∧ π u < π v ∧ ∀ t : Fin n, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S

/-- Coordinate-level occurrence predicate for `(21, S)` at `(u, v)` in `π`. -/
def IsOcc21 {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  u < v ∧ π v < π u ∧ ∀ t : Fin n, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S

/-- Coordinate-level occurrence predicate for `(123, R)` at `(i, u, v)` in `π`. -/
def IsOcc123 {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (i u v : Fin n) : Prop :=
  i < u ∧ u < v ∧ π i < π u ∧ π u < π v ∧
    ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ R

/-- Coordinate-level occurrence predicate for `(132, R)` at `(i, u, v)` in `π`. -/
def IsOcc132 {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (i u v : Fin n) : Prop :=
  i < u ∧ u < v ∧ π i < π v ∧ π v < π u ∧
    ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ R

theorem isOcc12_def {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    IsOcc12 S π u v ↔
      u < v ∧ π u < π v ∧ ∀ t : Fin n, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S := by
  rfl

theorem isOcc21_def {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    IsOcc21 S π u v ↔
      u < v ∧ π v < π u ∧ ∀ t : Fin n, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S := by
  rfl

theorem isOcc123_def {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc123 R π i u v ↔ i < u ∧ u < v ∧ π i < π u ∧ π u < π v ∧
      ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ R := by
  rfl

theorem isOcc132_def {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc132 R π i u v ↔ i < u ∧ u < v ∧ π i < π v ∧ π v < π u ∧
      ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ R := by
  rfl

instance instDecidableIsOcc12 {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (u v : Fin n) : Decidable (IsOcc12 S π u v) :=
  decidable_of_iff _ (isOcc12_def S π u v).symm

instance instDecidableIsOcc21 {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (u v : Fin n) : Decidable (IsOcc21 S π u v) :=
  decidable_of_iff _ (isOcc21_def S π u v).symm

instance instDecidableIsOcc123 {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (i u v : Fin n) : Decidable (IsOcc123 R π i u v) :=
  decidable_of_iff _ (isOcc123_def R π i u v).symm

instance instDecidableIsOcc132 {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (i u v : Fin n) : Decidable (IsOcc132 R π i u v) :=
  decidable_of_iff _ (isOcc132_def R π i u v).symm

/-- Finset of `(12, S)` occurrences `(u, v)` in `π`. -/
def occ12Finset {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ IsOcc12 S π p.1 p.2)

/-- Finset of `(21, S)` occurrences `(u, v)` in `π`. -/
def occ21Finset {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ IsOcc21 S π p.1 p.2)

/-- Finset of `(123, R)` occurrences `(i, u, v)` in `π`. -/
def occ123Finset {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ IsOcc123 R π p.1 p.2.1 p.2.2)

/-- Finset of `(132, R)` occurrences `(i, u, v)` in `π`. -/
def occ132Finset {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ IsOcc132 R π p.1 p.2.1 p.2.2)

@[simp] theorem mem_occ12Finset {n : ℕ} {S : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    {p : Fin n × Fin n} : p ∈ occ12Finset S π ↔ IsOcc12 S π p.1 p.2 := by
  simp [occ12Finset]

@[simp] theorem mem_occ21Finset {n : ℕ} {S : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    {p : Fin n × Fin n} : p ∈ occ21Finset S π ↔ IsOcc21 S π p.1 p.2 := by
  simp [occ21Finset]

@[simp] theorem mem_occ123Finset {n : ℕ} {R : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    {p : Fin n × Fin n × Fin n} : p ∈ occ123Finset R π ↔ IsOcc123 R π p.1 p.2.1 p.2.2 := by
  simp [occ123Finset]

@[simp] theorem mem_occ132Finset {n : ℕ} {R : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    {p : Fin n × Fin n × Fin n} : p ∈ occ132Finset R π ↔ IsOcc132 R π p.1 p.2.1 p.2.2 := by
  simp [occ132Finset]

private def mkPairEmb {n : ℕ} {τ : PatternPerm} (hsz : τ.size = 2) {u v : Fin n} (huv : u < v) :
    Fin τ.size ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun a ↦ if a.val = 0 then u else v) fun a b hab ↦ by
    have _ha : a.val < 2 := hsz ▸ a.isLt
    have _hb : b.val < 2 := hsz ▸ b.isLt
    have _hlt : a.val < b.val := hab
    have ha0 : a.val = 0 := by omega
    have hb1 : b.val = 1 := by omega
    simp [ha0, hb1, huv]

private def mkTripleEmb {n : ℕ} {τ : PatternPerm} (hsz : τ.size = 3) {i u v : Fin n}
    (hiu : i < u) (huv : u < v) : Fin τ.size ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ if a.val = 0 then i else if a.val = 1 then u else v) fun a b hab ↦ by
    have _ha : a.val < 3 := hsz ▸ a.isLt
    have _hb : b.val < 3 := hsz ▸ b.isLt
    have _hlt : a.val < b.val := hab
    have hcases : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) := by
      omega
    rcases hcases with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · simp [ha', hb', hiu]
    · simp [ha', hb', hiu.trans huv]
    · simp [ha', hb', huv]

private lemma img_map_len2 {k n : ℕ} (hsz : k = 2) (e : Fin k ↪o Fin n) :
    Finset.univ.map e.toEmbedding = {e ⟨0, by omega⟩, e ⟨1, by omega⟩} := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩

private lemma img_map_len3 {k n : ℕ} (hsz : k = 3) (e : Fin k ↪o Fin n) :
    Finset.univ.map e.toEmbedding = {e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩} := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩

private lemma meshBox_val_eq_boxCoord {k n : ℕ} (e : Fin k ↪o Fin n)
    (π : Equiv.Perm (Fin n)) (t : Fin n) :
    ((Equiv.Perm.meshBox e π t).1.val, (Equiv.Perm.meshBox e π t).2.val) =
      boxCoord (Finset.univ.map e.toEmbedding) π t := by
  rw [boxCoord_def]
  apply Prod.ext
  · dsimp only
    rw [Equiv.Perm.fst_meshBox, Equiv.Perm.val_meshBoxX]
    refine Finset.card_bij (fun a _ ↦ e a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) fun s hs ↦ ?_
    obtain ⟨hs_img, hst⟩ := Finset.mem_filter.mp hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hs_img
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩
  · dsimp only
    rw [Equiv.Perm.snd_meshBox, Equiv.Perm.val_meshBoxY]
    refine Finset.card_bij (fun a _ ↦ e a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) fun s hs ↦ ?_
    obtain ⟨hs_img, hst⟩ := Finset.mem_filter.mp hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hs_img
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩

theorem meshOccCount_pat12_eq_card {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat12 S) = (occ12Finset S π).card := by
  rw [pat12_def, Equiv.Perm.meshCount_def]
  let a0 : Fin perm12.size := ⟨0, by decide⟩
  let a1 : Fin perm12.size := ⟨1, by decide⟩
  refine Finset.card_bij (fun f _ ↦ (f a0, f a1))
    (fun f _ ↦ ?_) (fun _ _ _ _ hfg ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_occ12Finset]
    dsimp only
    have himg : Finset.univ.map f.toOrderEmbedding.toEmbedding = {f a0, f a1} :=
      img_map_len2 rfl f.toOrderEmbedding
    have h01 : f a0 < f a1 := f.strictMono (by decide : a0 < a1)
    have hv01 : π (f a0) < π (f a1) :=
      (f.apply_lt_iff a0 a1).mpr (show perm12.perm a0 < perm12.perm a1 by decide)
    refine ⟨h01, hv01, fun t htu htv hmem ↦ ?_⟩
    have ht : t ∉ Finset.univ.map f.toOrderEmbedding.toEmbedding := by
      rw [himg]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨htu, htv⟩
    have hbox : ((Equiv.Perm.meshBox f.toOrderEmbedding π t).1.val,
        (Equiv.Perm.meshBox f.toOrderEmbedding π t).2.val) ∈ S := by
      rw [meshBox_val_eq_boxCoord, himg]; exact hmem
    exact f.avoids_shaded t ht (mem_shaded_ofBoxSet.mpr hbox)
  · refine Equiv.Perm.MeshEmbedding.ext fun ⟨a, ha⟩ ↦ ?_
    have hcases : a = 0 ∨ a = 1 := by change a < 2 at ha; omega
    rcases hcases with rfl | rfl
    · exact (Prod.mk.inj hfg).1
    · exact (Prod.mk.inj hfg).2
  · rcases p with ⟨u, v⟩
    rw [mem_occ12Finset] at hp
    dsimp only at hp
    rcases hp with ⟨huv, hπuv, hno⟩
    let e : Fin perm12.size ↪o Fin n := mkPairEmb rfl huv
    have himg : Finset.univ.map e.toEmbedding = {u, v} := img_map_len2 rfl e
    let f : Equiv.Perm.MeshEmbedding (ofBoxSet perm12 S) π :=
      { toOrderEmbedding := e
        orderIso_values := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have ha' : a = 0 ∨ a = 1 := by change a < 2 at ha; omega
          have hb' : b = 0 ∨ b = 1 := by change b < 2 at hb; omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          · exact ⟨fun _ ↦ (by decide : perm12.perm ⟨0, by decide⟩ < perm12.perm ⟨1, by decide⟩),
              fun _ ↦ hπuv⟩
          · exact ⟨fun h ↦ absurd h (asymm hπuv), fun h ↦ absurd h
              (by decide : ¬ perm12.perm ⟨1, by decide⟩ < perm12.perm ⟨0, by decide⟩)⟩
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
        avoids_shaded := fun t ht hsh ↦ by
          have htu : t ≠ u := fun h ↦
            ht (Finset.mem_map.mpr ⟨a0, Finset.mem_univ _, h.symm⟩)
          have htv : t ≠ v := fun h ↦
            ht (Finset.mem_map.mpr ⟨a1, Finset.mem_univ _, h.symm⟩)
          have hmem : boxCoord {u, v} π t ∈ S := by
            rw [← himg, ← meshBox_val_eq_boxCoord]; exact mem_shaded_ofBoxSet.mp hsh
          exact hno t htu htv hmem }
    exact ⟨f, Equiv.Perm.mem_meshEmbeddings f, rfl⟩

theorem meshOccCount_pat21_eq_card {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat21 S) = (occ21Finset S π).card := by
  rw [pat21_def, Equiv.Perm.meshCount_def]
  let a0 : Fin perm21.size := ⟨0, by decide⟩
  let a1 : Fin perm21.size := ⟨1, by decide⟩
  refine Finset.card_bij (fun f _ ↦ (f a0, f a1))
    (fun f _ ↦ ?_) (fun _ _ _ _ hfg ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_occ21Finset]
    dsimp only
    have himg : Finset.univ.map f.toOrderEmbedding.toEmbedding = {f a0, f a1} :=
      img_map_len2 rfl f.toOrderEmbedding
    have h01 : f a0 < f a1 := f.strictMono (by decide : a0 < a1)
    have hv10 : π (f a1) < π (f a0) :=
      (f.apply_lt_iff a1 a0).mpr (show perm21.perm a1 < perm21.perm a0 by decide)
    refine ⟨h01, hv10, fun t htu htv hmem ↦ ?_⟩
    have ht : t ∉ Finset.univ.map f.toOrderEmbedding.toEmbedding := by
      rw [himg]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨htu, htv⟩
    have hbox : ((Equiv.Perm.meshBox f.toOrderEmbedding π t).1.val,
        (Equiv.Perm.meshBox f.toOrderEmbedding π t).2.val) ∈ S := by
      rw [meshBox_val_eq_boxCoord, himg]; exact hmem
    exact f.avoids_shaded t ht (mem_shaded_ofBoxSet.mpr hbox)
  · refine Equiv.Perm.MeshEmbedding.ext fun ⟨a, ha⟩ ↦ ?_
    have hcases : a = 0 ∨ a = 1 := by change a < 2 at ha; omega
    rcases hcases with rfl | rfl
    · exact (Prod.mk.inj hfg).1
    · exact (Prod.mk.inj hfg).2
  · rcases p with ⟨u, v⟩
    rw [mem_occ21Finset] at hp
    dsimp only at hp
    rcases hp with ⟨huv, hπvu, hno⟩
    let e : Fin perm21.size ↪o Fin n := mkPairEmb rfl huv
    have himg : Finset.univ.map e.toEmbedding = {u, v} := img_map_len2 rfl e
    let f : Equiv.Perm.MeshEmbedding (ofBoxSet perm21 S) π :=
      { toOrderEmbedding := e
        orderIso_values := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have ha' : a = 0 ∨ a = 1 := by change a < 2 at ha; omega
          have hb' : b = 0 ∨ b = 1 := by change b < 2 at hb; omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          · exact ⟨fun h ↦ absurd h (asymm hπvu), fun h ↦ absurd h
              (by decide : ¬ perm21.perm ⟨0, by decide⟩ < perm21.perm ⟨1, by decide⟩)⟩
          · exact ⟨fun _ ↦ (by decide : perm21.perm ⟨1, by decide⟩ < perm21.perm ⟨0, by decide⟩),
              fun _ ↦ hπvu⟩
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
        avoids_shaded := fun t ht hsh ↦ by
          have htu : t ≠ u := fun h ↦
            ht (Finset.mem_map.mpr ⟨a0, Finset.mem_univ _, h.symm⟩)
          have htv : t ≠ v := fun h ↦
            ht (Finset.mem_map.mpr ⟨a1, Finset.mem_univ _, h.symm⟩)
          have hmem : boxCoord {u, v} π t ∈ S := by
            rw [← himg, ← meshBox_val_eq_boxCoord]; exact mem_shaded_ofBoxSet.mp hsh
          exact hno t htu htv hmem }
    exact ⟨f, Equiv.Perm.mem_meshEmbeddings f, rfl⟩

theorem meshOccCount_pat123_eq_card {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 R) = (occ123Finset R π).card := by
  rw [pat123_def, Equiv.Perm.meshCount_def]
  let a0 : Fin perm123.size := ⟨0, by decide⟩
  let a1 : Fin perm123.size := ⟨1, by decide⟩
  let a2 : Fin perm123.size := ⟨2, by decide⟩
  refine Finset.card_bij (fun f _ ↦ (f a0, f a1, f a2))
    (fun f _ ↦ ?_) (fun _ _ _ _ hfg ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_occ123Finset]
    dsimp only
    have himg : Finset.univ.map f.toOrderEmbedding.toEmbedding = {f a0, f a1, f a2} :=
      img_map_len3 rfl f.toOrderEmbedding
    have h01 : f a0 < f a1 := f.strictMono (by decide : a0 < a1)
    have h12 : f a1 < f a2 := f.strictMono (by decide : a1 < a2)
    have hv01 : π (f a0) < π (f a1) :=
      (f.apply_lt_iff a0 a1).mpr (show perm123.perm a0 < perm123.perm a1 by decide)
    have hv12 : π (f a1) < π (f a2) :=
      (f.apply_lt_iff a1 a2).mpr (show perm123.perm a1 < perm123.perm a2 by decide)
    refine ⟨h01, h12, hv01, hv12, fun t hti htu htv hmem ↦ ?_⟩
    have ht : t ∉ Finset.univ.map f.toOrderEmbedding.toEmbedding := by
      rw [himg]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hti, htu, htv⟩
    have hbox : ((Equiv.Perm.meshBox f.toOrderEmbedding π t).1.val,
        (Equiv.Perm.meshBox f.toOrderEmbedding π t).2.val) ∈ R := by
      rw [meshBox_val_eq_boxCoord, himg]; exact hmem
    exact f.avoids_shaded t ht (mem_shaded_ofBoxSet.mpr hbox)
  · refine Equiv.Perm.MeshEmbedding.ext fun ⟨a, ha⟩ ↦ ?_
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by change a < 3 at ha; omega
    rcases hcases with rfl | rfl | rfl
    · exact (Prod.mk.inj hfg).1
    · exact (Prod.mk.inj (Prod.mk.inj hfg).2).1
    · exact (Prod.mk.inj (Prod.mk.inj hfg).2).2
  · rcases p with ⟨i, u, v⟩
    rw [mem_occ123Finset] at hp
    dsimp only at hp
    rcases hp with ⟨hiu, huv, hπiu, hπuv, hno⟩
    have hπiv : π i < π v := hπiu.trans hπuv
    let e : Fin perm123.size ↪o Fin n := mkTripleEmb rfl hiu huv
    have himg : Finset.univ.map e.toEmbedding = {i, u, v} := img_map_len3 rfl e
    let f : Equiv.Perm.MeshEmbedding (ofBoxSet perm123 R) π :=
      { toOrderEmbedding := e
        orderIso_values := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by change a < 3 at ha; omega
          have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by change b < 3 at hb; omega
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          · exact ⟨fun _ ↦
              (by decide : perm123.perm ⟨0, by decide⟩ < perm123.perm ⟨1, by decide⟩),
              fun _ ↦ hπiu⟩
          · exact ⟨fun _ ↦
              (by decide : perm123.perm ⟨0, by decide⟩ < perm123.perm ⟨2, by decide⟩),
              fun _ ↦ hπiv⟩
          · exact ⟨fun h ↦ absurd h (asymm hπiu), fun h ↦ absurd h
              (by decide : ¬ perm123.perm ⟨1, by decide⟩ < perm123.perm ⟨0, by decide⟩)⟩
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          · exact ⟨fun _ ↦
              (by decide : perm123.perm ⟨1, by decide⟩ < perm123.perm ⟨2, by decide⟩),
              fun _ ↦ hπuv⟩
          · exact ⟨fun h ↦ absurd h (asymm hπiv), fun h ↦ absurd h
              (by decide : ¬ perm123.perm ⟨2, by decide⟩ < perm123.perm ⟨0, by decide⟩)⟩
          · exact ⟨fun h ↦ absurd h (asymm hπuv), fun h ↦ absurd h
              (by decide : ¬ perm123.perm ⟨2, by decide⟩ < perm123.perm ⟨1, by decide⟩)⟩
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
        avoids_shaded := fun t ht hsh ↦ by
          have hti : t ≠ i := fun h ↦
            ht (Finset.mem_map.mpr ⟨a0, Finset.mem_univ _, h.symm⟩)
          have htu : t ≠ u := fun h ↦
            ht (Finset.mem_map.mpr ⟨a1, Finset.mem_univ _, h.symm⟩)
          have htv : t ≠ v := fun h ↦
            ht (Finset.mem_map.mpr ⟨a2, Finset.mem_univ _, h.symm⟩)
          have hmem : boxCoord {i, u, v} π t ∈ R := by
            rw [← himg, ← meshBox_val_eq_boxCoord]; exact mem_shaded_ofBoxSet.mp hsh
          exact hno t hti htu htv hmem }
    exact ⟨f, Equiv.Perm.mem_meshEmbeddings f, rfl⟩

theorem meshOccCount_pat132_eq_card {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 R) = (occ132Finset R π).card := by
  rw [pat132_def, Equiv.Perm.meshCount_def]
  let a0 : Fin perm132.size := ⟨0, by decide⟩
  let a1 : Fin perm132.size := ⟨1, by decide⟩
  let a2 : Fin perm132.size := ⟨2, by decide⟩
  refine Finset.card_bij (fun f _ ↦ (f a0, f a1, f a2))
    (fun f _ ↦ ?_) (fun _ _ _ _ hfg ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_occ132Finset]
    dsimp only
    have himg : Finset.univ.map f.toOrderEmbedding.toEmbedding = {f a0, f a1, f a2} :=
      img_map_len3 rfl f.toOrderEmbedding
    have h01 : f a0 < f a1 := f.strictMono (by decide : a0 < a1)
    have h12 : f a1 < f a2 := f.strictMono (by decide : a1 < a2)
    have hv02 : π (f a0) < π (f a2) :=
      (f.apply_lt_iff a0 a2).mpr (show perm132.perm a0 < perm132.perm a2 by decide)
    have hv21 : π (f a2) < π (f a1) :=
      (f.apply_lt_iff a2 a1).mpr (show perm132.perm a2 < perm132.perm a1 by decide)
    refine ⟨h01, h12, hv02, hv21, fun t hti htu htv hmem ↦ ?_⟩
    have ht : t ∉ Finset.univ.map f.toOrderEmbedding.toEmbedding := by
      rw [himg]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hti, htu, htv⟩
    have hbox : ((Equiv.Perm.meshBox f.toOrderEmbedding π t).1.val,
        (Equiv.Perm.meshBox f.toOrderEmbedding π t).2.val) ∈ R := by
      rw [meshBox_val_eq_boxCoord, himg]; exact hmem
    exact f.avoids_shaded t ht (mem_shaded_ofBoxSet.mpr hbox)
  · refine Equiv.Perm.MeshEmbedding.ext fun ⟨a, ha⟩ ↦ ?_
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by change a < 3 at ha; omega
    rcases hcases with rfl | rfl | rfl
    · exact (Prod.mk.inj hfg).1
    · exact (Prod.mk.inj (Prod.mk.inj hfg).2).1
    · exact (Prod.mk.inj (Prod.mk.inj hfg).2).2
  · rcases p with ⟨i, u, v⟩
    rw [mem_occ132Finset] at hp
    dsimp only at hp
    rcases hp with ⟨hiu, huv, hπiv, hπvu, hno⟩
    have hπiu : π i < π u := hπiv.trans hπvu
    let e : Fin perm132.size ↪o Fin n := mkTripleEmb rfl hiu huv
    have himg : Finset.univ.map e.toEmbedding = {i, u, v} := img_map_len3 rfl e
    let f : Equiv.Perm.MeshEmbedding (ofBoxSet perm132 R) π :=
      { toOrderEmbedding := e
        orderIso_values := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by change a < 3 at ha; omega
          have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by change b < 3 at hb; omega
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          · exact ⟨fun _ ↦
              (by decide : perm132.perm ⟨0, by decide⟩ < perm132.perm ⟨1, by decide⟩),
              fun _ ↦ hπiu⟩
          · exact ⟨fun _ ↦
              (by decide : perm132.perm ⟨0, by decide⟩ < perm132.perm ⟨2, by decide⟩),
              fun _ ↦ hπiv⟩
          · exact ⟨fun h ↦ absurd h (asymm hπiu), fun h ↦ absurd h
              (by decide : ¬ perm132.perm ⟨1, by decide⟩ < perm132.perm ⟨0, by decide⟩)⟩
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          · exact ⟨fun h ↦ absurd h (asymm hπvu), fun h ↦ absurd h
              (by decide : ¬ perm132.perm ⟨1, by decide⟩ < perm132.perm ⟨2, by decide⟩)⟩
          · exact ⟨fun h ↦ absurd h (asymm hπiv), fun h ↦ absurd h
              (by decide : ¬ perm132.perm ⟨2, by decide⟩ < perm132.perm ⟨0, by decide⟩)⟩
          · exact ⟨fun _ ↦
              (by decide : perm132.perm ⟨2, by decide⟩ < perm132.perm ⟨1, by decide⟩),
              fun _ ↦ hπvu⟩
          · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
        avoids_shaded := fun t ht hsh ↦ by
          have hti : t ≠ i := fun h ↦
            ht (Finset.mem_map.mpr ⟨a0, Finset.mem_univ _, h.symm⟩)
          have htu : t ≠ u := fun h ↦
            ht (Finset.mem_map.mpr ⟨a1, Finset.mem_univ _, h.symm⟩)
          have htv : t ≠ v := fun h ↦
            ht (Finset.mem_map.mpr ⟨a2, Finset.mem_univ _, h.symm⟩)
          have hmem : boxCoord {i, u, v} π t ∈ R := by
            rw [← himg, ← meshBox_val_eq_boxCoord]; exact mem_shaded_ofBoxSet.mp hsh
          exact hno t hti htu htv hmem }
    exact ⟨f, Equiv.Perm.mem_meshEmbeddings f, rfl⟩

/-! ### Transposition duality and universal at-most-one equidistribution -/

/-- Swapping two positions `u, v ∈ A` in `π` preserves `boxCoord A` at every outsider `t ≠ u, v`. -/
theorem boxCoord_mul_swap {n : ℕ} {A : Finset (Fin n)} {u v t : Fin n} (π : Equiv.Perm (Fin n))
    (hu : u ∈ A) (hv : v ∈ A) (htu : t ≠ u) (htv : t ≠ v) :
    boxCoord A (π * Equiv.swap u v) t = boxCoord A π t := by
  rw [boxCoord_def, boxCoord_def]
  congr 1
  have ht_swap : (π * Equiv.swap u v) t = π t := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htu htv]
  rw [ht_swap]
  refine Finset.card_bij (fun s _ ↦ Equiv.swap u v s) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ (Equiv.swap u v).injective h) (fun s hs ↦ ?_)
  · rw [Finset.mem_filter] at hs ⊢
    refine ⟨?_, by simpa [Equiv.Perm.mul_apply] using hs.2⟩
    by_cases hsu : s = u
    · subst hsu; simpa using hv
    · by_cases hsv : s = v
      · subst hsv; simpa using hu
      · rw [Equiv.swap_apply_of_ne_of_ne hsu hsv]; exact hs.1
  · rw [Finset.mem_filter] at hs
    refine ⟨Equiv.swap u v s, Finset.mem_filter.mpr ⟨?_, ?_⟩, Equiv.swap_apply_self u v s⟩
    · by_cases hsu : s = u
      · subst hsu; simpa using hv
      · by_cases hsv : s = v
        · subst hsv; simpa using hu
        · rw [Equiv.swap_apply_of_ne_of_ne hsu hsv]; exact hs.1
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_self] using hs.2

theorem isOcc12_mul_swap_iff {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (u v : Fin n) : IsOcc12 S (π * Equiv.swap u v) u v ↔ IsOcc21 S π u v := by
  unfold IsOcc12 IsOcc21
  refine and_congr_right fun _huv ↦ ?_
  have hu : (π * Equiv.swap u v) u = π v := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hv : (π * Equiv.swap u v) v = π u := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [hu, hv]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun htu ↦
    imp_congr_right fun htv ↦ ?_
  rw [boxCoord_mul_swap π (by simp) (by simp) htu htv]

theorem isOcc21_mul_swap_iff {n : ℕ} (S : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (u v : Fin n) : IsOcc21 S (π * Equiv.swap u v) u v ↔ IsOcc12 S π u v := by
  have h := isOcc12_mul_swap_iff S (π * Equiv.swap u v) u v
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h
  exact h.symm

theorem isOcc123_mul_swap_iff {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (i u v : Fin n) : IsOcc123 R (π * Equiv.swap u v) i u v ↔ IsOcc132 R π i u v := by
  unfold IsOcc123 IsOcc132
  refine and_congr_right fun hiu ↦ and_congr_right fun huv ↦ ?_
  have hiu' : i ≠ u := ne_of_lt hiu
  have hiv' : i ≠ v := ne_of_lt (hiu.trans huv)
  have hi : (π * Equiv.swap u v) i = π i := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hiu' hiv']
  have hu : (π * Equiv.swap u v) u = π v := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hv : (π * Equiv.swap u v) v = π u := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [hi, hu, hv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦
    imp_congr_right fun _ ↦ imp_congr_right fun htu ↦ imp_congr_right fun htv ↦ ?_
  rw [boxCoord_mul_swap π (by simp) (by simp) htu htv]

theorem isOcc132_mul_swap_iff {n : ℕ} (R : Finset (ℕ × ℕ)) (π : Equiv.Perm (Fin n))
    (i u v : Fin n) : IsOcc132 R (π * Equiv.swap u v) i u v ↔ IsOcc123 R π i u v := by
  have h := isOcc123_mul_swap_iff R (π * Equiv.swap u v) i u v
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h
  exact h.symm

/-- Total `(12, S)` occurrences across `S_n` equal total `(21, S)` occurrences for every `S`. -/
theorem sum_meshOccCount_pat12_eq_pat21 (n : ℕ) (S : Finset (ℕ × ℕ)) :
    (∑ π : Equiv.Perm (Fin n), π.meshCount (pat12 S)) =
      ∑ π : Equiv.Perm (Fin n), π.meshCount (pat21 S) := by
  simp_rw [meshOccCount_pat12_eq_card, meshOccCount_pat21_eq_card, occ12Finset, occ21Finset,
    Finset.card_filter]
  rw [Finset.sum_comm, @Finset.sum_comm _ _ (Equiv.Perm (Fin n))]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap u v)) _ _ fun π ↦ ?_
  change (if IsOcc12 S π u v then 1 else 0) =
    if IsOcc21 S (π * Equiv.swap u v) u v then 1 else 0
  simp [isOcc21_mul_swap_iff]

/-- Total `(123, R)` occurrences across `S_n` equal total `(132, R)` occurrences for every `R`. -/
theorem sum_meshOccCount_pat123_eq_pat132 (n : ℕ) (R : Finset (ℕ × ℕ)) :
    (∑ π : Equiv.Perm (Fin n), π.meshCount (pat123 R)) =
      ∑ π : Equiv.Perm (Fin n), π.meshCount (pat132 R) := by
  simp_rw [meshOccCount_pat123_eq_card, meshOccCount_pat132_eq_card, occ123Finset, occ132Finset,
    Finset.card_filter]
  rw [Finset.sum_comm, @Finset.sum_comm _ _ (Equiv.Perm (Fin n))]
  refine Finset.sum_congr rfl fun ⟨i, u, v⟩ _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap u v)) _ _ fun π ↦ ?_
  change (if IsOcc123 R π i u v then 1 else 0) =
    if IsOcc132 R (π * Equiv.swap u v) i u v then 1 else 0
  simp [isOcc132_mul_swap_iff]

/-- General finite-fiber symmetry criterion: if two `ℕ`-valued statistics on `F` are bounded by `1`
and have equal sums over `F`, then their joint distribution on `F` is symmetric. -/
theorem card_filter_symm_of_le_one_of_sum_eq {α : Type*} (F : Finset α) (c₁ c₂ : α → ℕ)
    (h₁ : ∀ x ∈ F, c₁ x ≤ 1) (h₂ : ∀ x ∈ F, c₂ x ≤ 1)
    (hsum : ∑ x ∈ F, c₁ x = ∑ x ∈ F, c₂ x) (k ℓ : ℕ) :
    #{x ∈ F | c₁ x = k ∧ c₂ x = ℓ} = #{x ∈ F | c₁ x = ℓ ∧ c₂ x = k} := by
  classical
  have hsum1 : ∑ x ∈ F, c₁ x = #{x ∈ F | c₁ x = 1} := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have := h₁ x hx; split_ifs <;> omega
  have hsum2 : ∑ x ∈ F, c₂ x = #{x ∈ F | c₂ x = 1} := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have := h₂ x hx; split_ifs <;> omega
  have hsplit1 : #{x ∈ F | c₁ x = 1} =
      #{x ∈ F | c₁ x = 1 ∧ c₂ x = 0} + #{x ∈ F | c₁ x = 1 ∧ c₂ x = 1} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hx, hc1⟩
        have := h₂ x hx
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with hc2 | hc2
        · exact Or.inl ⟨hx, hc1, hc2⟩
        · exact Or.inr ⟨hx, hc1, hc2⟩
      · rintro (⟨hx, hc1, _⟩ | ⟨hx, hc1, _⟩) <;> exact ⟨hx, hc1⟩
    · rw [Finset.disjoint_filter]
      intro _ _ h0 h1; omega
  have hsplit2 : #{x ∈ F | c₂ x = 1} =
      #{x ∈ F | c₁ x = 0 ∧ c₂ x = 1} + #{x ∈ F | c₁ x = 1 ∧ c₂ x = 1} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hx, hc2⟩
        have := h₁ x hx
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with hc1 | hc1
        · exact Or.inl ⟨hx, hc1, hc2⟩
        · exact Or.inr ⟨hx, hc1, hc2⟩
      · rintro (⟨hx, _, hc2⟩ | ⟨hx, _, hc2⟩) <;> exact ⟨hx, hc2⟩
    · rw [Finset.disjoint_filter]
      intro _ _ h0 h1; omega
  have h10_01 : #{x ∈ F | c₁ x = 1 ∧ c₂ x = 0} = #{x ∈ F | c₁ x = 0 ∧ c₂ x = 1} := by
    omega
  by_cases hkℓ : k = ℓ
  · subst hkℓ; rfl
  · by_cases hk : 2 ≤ k
    · have lhs0 : #{x ∈ F | c₁ x = k ∧ c₂ x = ℓ} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx ⟨hc, _⟩; have := h₁ x hx; omega
      have rhs0 : #{x ∈ F | c₁ x = ℓ ∧ c₂ x = k} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx ⟨_, hc⟩; have := h₂ x hx; omega
      rw [lhs0, rhs0]
    · by_cases hℓ : 2 ≤ ℓ
      · have lhs0 : #{x ∈ F | c₁ x = k ∧ c₂ x = ℓ} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx ⟨_, hc⟩; have := h₂ x hx; omega
        have rhs0 : #{x ∈ F | c₁ x = ℓ ∧ c₂ x = k} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx ⟨hc, _⟩; have := h₁ x hx; omega
        rw [lhs0, rhs0]
      · have : (k = 1 ∧ ℓ = 0) ∨ (k = 0 ∧ ℓ = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h10_01
        · exact h10_01.symm

/-- Universal at-most-one criterion for `(12, S)` and `(21, S)`. -/
theorem isJointlyEquidistributed12And21_of_occ_le_one {S : Finset (ℕ × ℕ)}
    (h12 : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π.meshCount (pat12 S) ≤ 1)
    (h21 : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π.meshCount (pat21 S) ≤ 1) :
    IsJointlyEquidistributed12And21 S := by
  rw [isJointlyEquidistributed12And21_iff, isJointEquidistributed_def]
  intro n k ℓ
  rw [jointMeshCount_def, jointMeshCount_def]
  exact card_filter_symm_of_le_one_of_sum_eq Finset.univ
    (fun π ↦ π.meshCount (pat12 S)) (fun π ↦ π.meshCount (pat21 S))
    (fun π _ ↦ h12 n π) (fun π _ ↦ h21 n π) (sum_meshOccCount_pat12_eq_pat21 n S) k ℓ

/-- Universal at-most-one criterion for `(123, R)` and `(132, R)`. -/
theorem isJointlyEquidistributed123And132_of_occ_le_one {R : Finset (ℕ × ℕ)}
    (h123 : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π.meshCount (pat123 R) ≤ 1)
    (h132 : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π.meshCount (pat132 R) ≤ 1) :
    IsJointlyEquidistributed123And132 R := by
  rw [isJointlyEquidistributed123And132_iff, isJointEquidistributed_def]
  intro n k ℓ
  rw [jointMeshCount_def, jointMeshCount_def]
  exact card_filter_symm_of_le_one_of_sum_eq Finset.univ
    (fun π ↦ π.meshCount (pat123 R)) (fun π ↦ π.meshCount (pat132 R))
    (fun π _ ↦ h123 n π) (fun π _ ↦ h132 n π) (sum_meshOccCount_pat123_eq_pat132 n R) k ℓ

/-- Convenient sufficient condition at occurrence-tuple level for `occ_le_one` of `(12, S)`. -/
theorem meshOccCount_pat12_le_one_of_unique {n : ℕ} {S : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    (h : ∀ u₁ v₁ u₂ v₂, IsOcc12 S π u₁ v₁ → IsOcc12 S π u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    π.meshCount (pat12 S) ≤ 1 := by
  rw [meshOccCount_pat12_eq_card, Finset.card_le_one]
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂
  rw [mem_occ12Finset] at hp₁ hp₂
  exact Prod.ext (h u₁ v₁ u₂ v₂ hp₁ hp₂).1 (h u₁ v₁ u₂ v₂ hp₁ hp₂).2

/-- Convenient sufficient condition at occurrence-tuple level for `occ_le_one` of `(21, S)`. -/
theorem meshOccCount_pat21_le_one_of_unique {n : ℕ} {S : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    (h : ∀ u₁ v₁ u₂ v₂, IsOcc21 S π u₁ v₁ → IsOcc21 S π u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    π.meshCount (pat21 S) ≤ 1 := by
  rw [meshOccCount_pat21_eq_card, Finset.card_le_one]
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂
  rw [mem_occ21Finset] at hp₁ hp₂
  exact Prod.ext (h u₁ v₁ u₂ v₂ hp₁ hp₂).1 (h u₁ v₁ u₂ v₂ hp₁ hp₂).2

/-- Convenient sufficient condition at occurrence-tuple level for `occ_le_one` of `(123, R)`. -/
theorem meshOccCount_pat123_le_one_of_unique {n : ℕ} {R : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    (h : ∀ i₁ u₁ v₁ i₂ u₂ v₂, IsOcc123 R π i₁ u₁ v₁ → IsOcc123 R π i₂ u₂ v₂ →
      i₁ = i₂ ∧ u₁ = u₂ ∧ v₁ = v₂) :
    π.meshCount (pat123 R) ≤ 1 := by
  rw [meshOccCount_pat123_eq_card, Finset.card_le_one]
  rintro ⟨i₁, u₁, v₁⟩ hp₁ ⟨i₂, u₂, v₂⟩ hp₂
  rw [mem_occ123Finset] at hp₁ hp₂
  rcases h i₁ u₁ v₁ i₂ u₂ v₂ hp₁ hp₂ with ⟨rfl, rfl, rfl⟩
  rfl

/-- Convenient sufficient condition at occurrence-tuple level for `occ_le_one` of `(132, R)`. -/
theorem meshOccCount_pat132_le_one_of_unique {n : ℕ} {R : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    (h : ∀ i₁ u₁ v₁ i₂ u₂ v₂, IsOcc132 R π i₁ u₁ v₁ → IsOcc132 R π i₂ u₂ v₂ →
      i₁ = i₂ ∧ u₁ = u₂ ∧ v₁ = v₂) :
    π.meshCount (pat132 R) ≤ 1 := by
  rw [meshOccCount_pat132_eq_card, Finset.card_le_one]
  rintro ⟨i₁, u₁, v₁⟩ hp₁ ⟨i₂, u₂, v₂⟩ hp₂
  rw [mem_occ132Finset] at hp₁ hp₂
  rcases h i₁ u₁ v₁ i₂ u₂ v₂ hp₁ hp₂ with ⟨rfl, rfl, rfl⟩
  rfl

end Papers.arxiv_2506_23148
