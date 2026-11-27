.. _sets_intro:

Introduction
------------

Example
~~~~~~~

In type theory, the logical foundation for this book, a *set* in a type :math:`X` is specified
by a predicate on :math:`X`.  For example, "the set of integers :math:`n` such that :math:`n\le 3`"
is a set in :math:`\mathbb{Z}`.

There is a standard notation for sets specified by predicates.  For example, the set described above
is written notationally as :math:`\{n:\mathbb{Z} \mid n\le 3\}`. Here is that set in Lean.

.. code-block:: lean

   #check {n : ℤ | n ≤ 3}

Note that the infoview confirms that the type of the expression is ``Set ℤ``, a set of integers.

A term of type :math:`X` *belongs to* a set in :math:`X` specified by some predicate, if the
predicate holds for that term.

.. admonition:: Problem

   Show that the integer 1 belongs to the set of integers :math:`\{n:\mathbb{Z} \mid n\le 3\}`.

.. admonition:: Solution

   :math:`1\le 3`.

Other phrasings you may see for this concept are that 1 *is a member of* the set
:math:`\{n:\mathbb{Z} \mid n\le 3\}`, or *is in* :math:`\{n:\mathbb{Z} \mid n\le 3\}`.  The notation is
:math:`1\in \{n:\mathbb{Z} \mid n\le 3\}`.

Here is this proof in Lean:

.. code-block:: lean

   example : 1 ∈ {n : ℤ | n ≤ 3} := by
     dsimp
     numbers

The tactic ``dsimp`` unfolds the definition of the set and of membership in that set, reducing it
to the goal

.. code-block:: lean

   ⊢ 1 ≤ 3

which is resolved by ``numbers``.

Example
~~~~~~~

The symbol :math:`\notin` is used for the negation of :math:`\in`.

.. admonition:: Problem

   Prove that :math:`10\notin \{n:\mathbb{N} \mid n\text{ is odd}\}`.

.. admonition:: Solution

   Since :math:`10=2\cdot 5`, we have that 10 is even, so it is not odd.

In the Lean proof below, the tactic ``dsimp`` cleans up the goal to

.. code-block:: lean

   ⊢ ¬Odd 10

which can then be solved by general-purpose methods.

.. code-block:: lean

   example : 10 ∉ {n : ℕ | Odd n} := by
     dsimp
     rw [← even_iff_not_odd]
     use 5
     numbers

Example
~~~~~~~

.. admonition:: Definition

   Let :math:`U` and :math:`V` be sets in the type :math:`X`.  The set :math:`U` *is a subset of*
   the set :math:`V`, if for all :math:`x` of type :math:`X`, if :math:`x\in U`, then :math:`x\in V`.

The statement ":math:`U` *is a subset of* :math:`V`" is expressed in notation as
:math:`U \subseteq V`.

In Lean the definition looks like this:

.. code-block:: lean

   def Set.Subset (U V : Set α) : Prop := ∀ ⦃x⦄, x ∈ U → x ∈ V

and the notation is ``U ⊆ V``.

.. admonition:: Problem

   Show that :math:`\{a:\mathbb{N} \mid 4\mid a\}\subseteq\{b:\mathbb{N} \mid 2\mid b\}`.

.. admonition:: Solution

   We will show that for all natural numbers :math:`a`, if :math:`4\mid a` then :math:`2\mid a`.
   Indeed, let :math:`a` be a natural number and suppose that :math:`4\mid a`.  Then there exists a
   natural number :math:`k` such that :math:`a=4k`, so

   .. math::

      a&=4a\\
      &=2(2k),

   so :math:`2\mid a`.

Here is that solution in Lean.  Note that after unfolding the definition using ``dsimp``
the goal state is simplified to

.. code-block:: lean

   ⊢ ∀ (x : ℕ), 4 ∣ x → 2 ∣ x

.. code-block:: lean

   example : {a : ℕ | 4 ∣ a} ⊆ {b : ℕ | 2 ∣ b} := by
     dsimp [Set.subset_def] -- optional
     intro a ha
     obtain ⟨k, hk⟩ := ha
     use 2 * k
     calc a = 4 * k := hk
       _ = 2 * (2 * k) := by ring

You can also check that the proof goes through without the ``dsimp`` line.

Example
~~~~~~~

The notation :math:`\not\subseteq` stands for "not a subset of".

.. admonition:: Problem

   Prove that :math:`\{x:\mathbb{R} \mid 0 \le x^2\}\not\subseteq \{t:\mathbb{R} \mid 0\le t\}`.

.. admonition:: Solution

   We will show that there exists a real number :math:`x`, such that :math:`0\le x^2` and
   :math:`x<0`.  Indeed, :math:`0\le (-3)^2` and :math:`-3<0`.

In Lean, after unfolding the definitions and negation-normalizing, the goal shows as

.. code-block:: lean

   ⊢ ∃ x, 0 ≤ x ^ 2 ∧ x < 0

This is the reformulation we state in the first sentence of the text proof.

.. code-block:: lean

   example : {x : ℝ | 0 ≤ x ^ 2} ⊈ {t : ℝ | 0 ≤ t} := by
     dsimp [Set.subset_def]
     push_neg
     use -3
     constructor
     · numbers
     · numbers

Example
~~~~~~~

To show that two sets are equal in Lean, we show that something is a member of one if and only if
it is a member of the other.  This is called the *set extensionality* property -- compare with the
*functional extensionality* property discussed in :numref:`Example %s <ext>`.

.. admonition:: Problem

   Prove that
   :math:`\{x:\mathbb{Z} \mid x\text{ is odd}\}= \{a:\mathbb{Z} \mid \exists k:\mathbb{Z}, a = 2k - 1\}`.

.. admonition:: Solution

   Let :math:`x` be an integer. We must show that :math:`x` is odd if and only if there exists an
   integer :math:`k` such that :math:`x=2k-1`.

   First, suppose that :math:`x` is odd.  Then there exists an integer
   :math:`l` such that :math:`x=2l+1`.  So

   .. math::

      x&=2l+1\\
      &=2(l+1)-1.

   Conversely, suppose that there exists an integer :math:`k` such that :math:`x=2k-1`.  Then

   .. math::

      x&=2k-1\\
      &=2(k-1)+1,

   so :math:`x` is odd.

In Lean, as usual, we invoke an extensionality property using the tactic ``ext``.  After unfolding
the definitions, the goal displays as

.. code-block:: lean

   ⊢ Int.Odd x ↔ ∃ k, x = 2 * k - 1

This is the reformulation of the problem which we had stated in the first paragraph of the text proof.

Here is the full proof in Lean.

.. code-block:: lean

   example : {x : ℤ | Int.Odd x} = {a : ℤ | ∃ k, a = 2 * k - 1} := by
     ext x
     dsimp
     constructor
     · intro h
       obtain ⟨l, hl⟩ := h
       use l + 1
       calc x = 2 * l + 1 := by rw [hl]
         _ = 2 * (l + 1) - 1 := by ring
     · intro h
       obtain ⟨k, hk⟩ := h
       use k - 1
       calc x = 2 * k - 1 := by rw [hk]
         _ = 2 * (k - 1) + 1 := by ring

Example
~~~~~~~

And to show that two sets are not equal in Lean, we produce an element of one which is not an
element of the other.

.. admonition:: Problem

   Show that :math:`\{a:\mathbb{N} \mid 4\mid a\}\ne\{b:\mathbb{N} \mid 2\mid b\}`.

.. admonition:: Solution

   We will show that there exists a natural number :math:`x` such that :math:`2\mid x` and
   :math:`4\not\mid x`.

   Indeed, let us show that :math:`6` has this property.  We have that :math:`6=2\cdot 3`, so
   :math:`2\mid 6`, and :math:`4\cdot 1 < 6 < 4 \cdot 2`, so :math:`4\not\mid 6`.

In Lean, after applying set extensionality, unfolding the definitions and negation-normalizing, the
goal state shows as

.. code-block:: text

   ⊢ ∃ x, 4 ∣ x ∧ ¬2 ∣ x ∨ ¬4 ∣ x ∧ 2 ∣ x

At this point we indicate our witness, 6, and specify that we will prove the right alternative,
``¬4 ∣ 6 ∧ 2 ∣ 6``.

.. code-block:: lean

   example : {a : ℕ | 4 ∣ a} ≠ {b : ℕ | 2 ∣ b} := by
     ext
     dsimp
     push_neg
     use 6
     right
     constructor
     · apply Nat.not_dvd_of_exists_lt_and_lt
       use 1
       constructor <;> numbers
     · use 3
       numbers

Example
~~~~~~~

.. admonition:: Problem

   Prove or disprove that :math:`\{k:\mathbb{Z} \mid 8\mid 5k\}=\{l:\mathbb{Z} \mid 8\mid l\}`.

.. admonition:: Solution

   The statement is true.

   Let :math:`n` be an integer. We will show that :math:`5n` is a multiple of 8 if and only if
   :math:`n` is.

   First, suppose that :math:`8\mid 5n`. Then there exists an integer :math:`a` such that
   :math:`5n=8a`. So

   .. math::

      n &= -3  (5  n) + 16 n \\
      &= -3  (8  a) + 16  n \\
      & = 8 (-3 a + 2  n),

   so :math:`8\mid n`.

   Conversely, suppose that :math:`8\mid n`. Then there exists an integer :math:`a` such that
   :math:`n=8a`. So

   .. math::

      5n &= 5(8a) \\
      &= 8(5a),

   so :math:`8\mid 5n`.

This problem turned out to be a disguised version of :numref:`Example %s <bezout_iff>`!

.. code-block:: lean

   example : {k : ℤ | 8 ∣ 5 * k} = {l : ℤ | 8 ∣ l} := by
     ext n
     dsimp
     constructor
     · intro hn
       obtain ⟨a, ha⟩ := hn
       use -3 * a + 2 * n
       calc
         n = -3 * (5 * n) + 16 * n := by ring
         _ = -3 * (8 * a) + 16 * n := by rw [ha]
         _ = 8 * (-3 * a + 2 * n) := by ring
     · intro hn
       obtain ⟨a, ha⟩ := hn
       use 5 * a
       calc 5 * n = 5 * (8 * a) := by rw [ha]
         _ = 8 * (5 * a) := by ring

Example
~~~~~~~

There is a special notation :math:`\{1,2,3\}` to refer to a finite set whose only elements are those
listed, here 1, 2 and 3.  By definition, :math:`\{1,2,3\}` means
:math:`\{x \mid x = 1 \lor x = 2 \lor x = 3\}`.  (The type, like :math:`\mathbb{N}` or
:math:`\mathbb{R}`, is usually inferred from context.)

.. admonition:: Problem

   Prove  that :math:`\{x:\mathbb{R} \mid x^2-x-2=0\}=\{-1, 2\}`.

.. admonition:: Solution

   Let :math:`x` be a real number. We must show that :math:`x ^ 2 - x - 2 = 0` if and only if
   :math:`x=-1` or :math:`x=2`.

   First, suppose that :math:`x ^ 2 - x - 2 = 0`.  Then

   .. math::

      (x+1)(x-2)&=x ^ 2 - x - 2\\
      &=0,

   so either :math:`x+1=0` or :math:`x-2=0`.  If the former, :math:`x=-1`. If the latter,
   :math:`x=2`.

   Conversely, suppose that  :math:`x=-1` or :math:`x=2`.

   **Case 1** (:math:`x=-1`): Then

   .. math::

      x^2-x-2&=(-1)^2-(-1)-2\\
      &=0.

   **Case 2** (:math:`x=2`): Then

   .. math::

      x^2-x-2&=2^2-2-2\\
      &=0.

In Lean, after applying set extensionality and unfolding the definitions, the goal is

.. code-block:: lean

   x ^ 2 - x - 2 = 0 ↔ x = -1 ∨ x = 2

and we start the written proof by explaining this.

.. code-block:: lean

   example : {x : ℝ | x ^ 2 - x - 2 = 0} = {-1, 2} := by
     ext x
     dsimp
     constructor
     · intro h
       have hx :=
       calc
         (x + 1) * (x - 2) = x ^ 2 - x - 2 := by ring
           _ = 0 := by rw [h]
       rw [mul_eq_zero] at hx
       obtain hx | hx := hx
       · left
         addarith [hx]
       · right
         addarith [hx]
     · intro h
       obtain h | h := h
       · calc x ^ 2 - x - 2 = (-1) ^ 2 - (-1) - 2 := by rw [h]
           _ = 0 := by numbers
       · calc x ^ 2 - x - 2 = 2 ^ 2 - 2 - 2 := by rw [h]
           _ = 0 := by numbers

Example
~~~~~~~

.. admonition:: Problem

   Prove  that :math:`\{1,3,6\} \subseteq\{t:\mathbb{Q} \mid t<10\}`.

.. admonition:: Solution

   We must show that for all rational numbers :math:`t`, if :math:`t=1` or :math:`t=3` or :math:`t=6`
   then :math:`t<10`.  Indeed, :math:`1<10`, :math:`3<10` and :math:`6<10`.

.. code-block:: lean

   example : {1, 3, 6} ⊆ {t : ℚ | t < 10} := by
     dsimp [Set.subset_def]
     intro t ht
     obtain h1 | h3 | h6 := ht
     · addarith [h1]
     · addarith [h3]
     · addarith [h6]

Exercises
~~~~~~~~~

1. Prove or disprove that :math:`4\in \{a:\mathbb{Q} \mid a<3\}`.

   .. code-block:: lean

      example : 4 ∈ {a : ℚ | a < 3} := by
        sorry

      example : 4 ∉ {a : ℚ | a < 3} := by
        sorry

2. Prove or disprove that :math:`6\in \{n:\mathbb{N} \mid n\mid 42\}`.

   .. code-block:: lean

      example : 6 ∈ {n : ℕ | n ∣ 42} := by
        sorry

      example : 6 ∉ {n : ℕ | n ∣ 42} := by
        sorry

3. Prove or disprove that :math:`8\in \{k:\mathbb{Z} \mid 5\mid k\}`.

   .. code-block:: lean

      example : 8 ∈ {k : ℤ | 5 ∣ k} := by
        sorry

      example : 8 ∉ {k : ℤ | 5 ∣ k} := by
        sorry

4. Prove or disprove that :math:`11\in \{n:\mathbb{N} \mid n\text{ is odd}\}`.

   .. code-block:: lean

      example : 11 ∈ {n : ℕ | Odd n} := by
        sorry

      example : 11 ∉ {n : ℕ | Odd n} := by
        sorry

5. Prove or disprove that :math:`-3\in \{x:\mathbb{R} \mid \forall y :\mathbb{R}, x\le y^2\}`.

   .. code-block:: lean

      example : -3 ∈ {x : ℝ | ∀ y : ℝ, x ≤ y ^ 2} := by
        sorry

      example : -3 ∉ {x : ℝ | ∀ y : ℝ, x ≤ y ^ 2} := by
        sorry

6. Prove or disprove that
   :math:`\{a:\mathbb{N} \mid 20\mid a\}\subseteq \{x:\mathbb{N} \mid 5 \mid x\}`.

   .. code-block:: lean

      example : {a : ℕ | 20 ∣ a} ⊆ {x : ℕ | 5 ∣ x} := by
        sorry

      example : {a : ℕ | 20 ∣ a} ⊈ {x : ℕ | 5 ∣ x} := by
        sorry

7. Prove or disprove that
   :math:`\{a:\mathbb{N} \mid 5\mid a\}\subseteq \{x:\mathbb{N} \mid 20 \mid x\}`.

   .. code-block:: lean

      example : {a : ℕ | 5 ∣ a} ⊆ {x : ℕ | 20 ∣ x} := by
        sorry

      example : {a : ℕ | 5 ∣ a} ⊈ {x : ℕ | 20 ∣ x} := by
        sorry

8. Prove or disprove that
   :math:`\{r:\mathbb{Z} \mid 3\mid r\}\subseteq \{s:\mathbb{Z} \mid 0 \le s\}`.

   .. code-block:: lean

      example : {r : ℤ | 3 ∣ r} ⊆ {s : ℤ | 0 ≤ s} := by
        sorry

      example : {r : ℤ | 3 ∣ r} ⊈ {s : ℤ | 0 ≤ s} := by
        sorry

9. Prove or disprove that
   :math:`\{m:\mathbb{Z} \mid m\ge 10\}\subseteq \{n:\mathbb{Z} \mid n^3-7n^2\geq 4n\}`.

   .. code-block:: lean

      example : {m : ℤ | m ≥ 10} ⊆ {n : ℤ | n ^ 3 - 7 * n ^ 2 ≥ 4 * n} := by
        sorry

      example : {m : ℤ | m ≥ 10} ⊈ {n : ℤ | n ^ 3 - 7 * n ^ 2 ≥ 4 * n} := by
        sorry

10. Prove or disprove that
    :math:`\{n:\mathbb{Z} \mid n\text{ is even}\}=\{a:\mathbb{Z} \mid a\equiv 6\mod 2\}`.

    .. code-block:: lean

       example : {n : ℤ | Even n} = {a : ℤ | a ≡ 6 [ZMOD 2]} := by
         sorry

       example : {n : ℤ | Even n} ≠ {a : ℤ | a ≡ 6 [ZMOD 2]} := by
         sorry

11. Prove or disprove that
    :math:`\{t:\mathbb{R} \mid t^2-5t+4=0\}=\{4\}`.

    .. code-block:: lean

       example : {t : ℝ | t ^ 2 - 5 * t + 4 = 0} = {4} := by
         sorry

       example : {t : ℝ | t ^ 2 - 5 * t + 4 = 0} ≠ {4} := by
         sorry

12. Prove or disprove that :math:`\{k:\mathbb{Z} \mid 8\mid 6k\}=\{l:\mathbb{Z} \mid 8\mid l\}`.

    .. code-block:: lean

       example : {k : ℤ | 8 ∣ 6 * k} = {l : ℤ | 8 ∣ l} := by
         sorry

       example : {k : ℤ | 8 ∣ 6 * k} ≠ {l : ℤ | 8 ∣ l} := by
         sorry

13. Prove or disprove that :math:`\{k:\mathbb{Z} \mid 7\mid 9k\}=\{l:\mathbb{Z} \mid 7\mid l\}`.

    .. code-block:: lean

       example : {k : ℤ | 7 ∣ 9 * k} = {l : ℤ | 7 ∣ l} := by
         sorry

       example : {k : ℤ | 7 ∣ 9 * k} ≠ {l : ℤ | 7 ∣ l} := by
         sorry

14. Prove or disprove that :math:`\{1,2,3\}=\{1,2\}`.

    .. code-block:: lean

       example : {1, 2, 3} = {1, 2} := by
         sorry

       example : {1, 2, 3} ≠ {1, 2} := by
         sorry

15. Prove  that :math:`\{x:\mathbb{R} \mid x^2+3x+2=0\}=\{-1, -2\}`.

    .. code-block:: lean

       example : {x : ℝ | x ^ 2 + 3 * x + 2 = 0} = {-1, -2} := by
         sorry
