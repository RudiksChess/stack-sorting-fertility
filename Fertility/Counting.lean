import Fertility

namespace Fertility
open List

/-- Un certificado enumera todo el conjunto, sin repetir elementos. -/
def Counts (P : Word → Prop) (n : Nat) :=
  ∃ l : List Word, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ P x

variable {P Q : Word → Prop} {n m : Nat}

theorem Counts.unique (h : Counts P n) (g : Counts P m) : n = m := by
  obtain ⟨s, hs, rfl, ps⟩ := h
  obtain ⟨t, ht, rfl, pt⟩ := g
  have eq : ∀ x, x ∈ s ↔ x ∈ t := fun x => (ps x).trans (pt x).symm
  clear ps pt
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons a t => simp at eq; exact False.elim ((eq a).1 rfl)
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := nodup_cons.mp hs
    have hat := (eq a).mp (by simp)
    have e : ∀ x, x ∈ s ↔ x ∈ t.erase a := by
      intro x
      rw [ht.mem_erase_iff, ← eq, mem_cons]
      by_cases hx : x = a
      · subst x; simp [ha]
      · simp [hx]
    have he := ih hs _ (ht.erase a) e
    rw [length_erase_of_mem hat] at he
    cases t with
    | nil => contradiction
    | cons b t => simp at he ⊢; exact he

theorem Counts.congr (h : Counts P n) (e : ∀ x, P x ↔ Q x) : Counts Q n := by
  obtain ⟨l, hl, hn, hp⟩ := h
  exact ⟨l, hl, hn, fun x => (hp x).trans (e x)⟩

theorem Counts.add (hp : Counts P n) (hq : Counts Q m)
    (hd : ∀ x, P x → Q x → False) : Counts (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨l, hl, rfl, el⟩ := hp
  obtain ⟨s, hs, rfl, es⟩ := hq
  exact ⟨l ++ s, nodup_append.mpr ⟨hl, hs, fun x hx y hy e =>
    hd x ((el x).mp hx) ((es x).mp (e ▸ hy))⟩, length_append, fun x => by
    simp only [mem_append, el, es]⟩

theorem Counts.mul (hp : Counts P n) (hq : Counts Q m) (f : Word → Word → Word)
    (inj : ∀ a b c d, P a → Q b → P c → Q d → f a b = f c d → a = c ∧ b = d) :
    Counts (fun x => ∃ a b, P a ∧ Q b ∧ x = f a b) (n*m) := by
  obtain ⟨l, hl, rfl, el⟩ := hp
  obtain ⟨s, hs, rfl, es⟩ := hq
  refine ⟨l.flatMap (fun a => s.map (f a)), ?_, ?_, ?_⟩
  · have sub : ∀ a ∈ l, P a := fun a ha => (el a).mp ha
    clear el
    induction l with
    | nil => simp
    | cons a l ih =>
      have pa := sub a (by simp)
      obtain ⟨ha, hl⟩ := nodup_cons.mp hl
      rw [flatMap_cons, nodup_append]
      refine ⟨?_, ih hl (fun x hx => sub x (by simp [hx])), ?_⟩
      · rw [Nodup, pairwise_map]
        exact Pairwise.imp_of_mem (fun {x y} hx hy hxy e =>
          hxy (inj a x a y pa ((es x).mp hx) pa ((es y).mp hy) e).2) hs
      · intro x hx y hy e
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
        obtain ⟨c, hc, hcy⟩ := mem_flatMap.mp hy
        obtain ⟨d, hd, rfl⟩ := mem_map.mp hcy
        have ac := (inj a b c d pa ((es b).mp hb) (sub c (by simp [hc])) ((es d).mp hd) e).1
        exact ha (ac ▸ hc)
  · clear hl el
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  · intro x
    simp only [mem_flatMap, mem_map, el, es]
    constructor
    · rintro ⟨a, pa, b, qb, rfl⟩; exact ⟨a, b, pa, qb, rfl⟩
    · rintro ⟨a, b, pa, qb, rfl⟩; exact ⟨a, pa, b, qb, rfl⟩

/-- Basta una lista finita que contenga todos los candidatos. -/
theorem count_exists (l : List Word) (h : ∀ x, P x → x ∈ l) : ∃ n, Counts P n := by
  classical
  induction l generalizing P with
  | nil => exact ⟨0, [], by simp, rfl, fun x => ⟨by simp, h x⟩⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih (P:=fun x => P x ∧ x ≠ a) (fun x hx =>
      (mem_cons.mp (h x hx.1)).resolve_left hx.2)
    by_cases ha : P a
    · have one : Counts (fun x => x = a) 1 := ⟨[a], by simp, rfl, by simp⟩
      refine ⟨_, (one.add hn (fun _ e he => he.2 e)).congr ?_⟩
      intro x; by_cases e : x = a
      · simp [e, ha]
      · simp [e]
    · refine ⟨n, hn.congr (fun x => ⟨And.left, fun hx => ⟨hx, ?_⟩⟩)⟩
      intro e; exact ha (e ▸ hx)

end Fertility
