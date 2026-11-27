.. _using_modular:

Modular arithmetic: calculations
--------------------------------

Example
~~~~~~~

Recall the problem from :numref:`Example %s <apply_mod_lemmas_example>`.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be integers, and suppose that :math:`a\equiv 2 \mod 4`.
   Show that :math:`a b ^ 2 + a ^ 2 b + 3 a \equiv 2 b ^ 2 + 2 ^ 2 \cdot b + 3 \cdot 2 \mod 4`.

After solving this and the many similar problems in :numref:`Section %s <theory_modular>`, you
probably feel like you can check the correctness of any statement of this style by sight.  And
that's great!  When we have built up enough theory that a particular class of statement can be
checked by sight, we will stop requiring detailed proofs.  So for now on we'll take such statements
for granted.

This is also usually the point at which it's easy to write a Lean tactic which checks the
correctness of a class of statement.  I've done exactly this, updating tactic ``rel`` to cover this
kind of statement.  We won't discuss tactic-writing in this book, but effectively, the tactic
now throws the lemmas ``Int.ModEq.add``, ``Int.ModEq.neg``, ``Int.ModEq.sub``, ``Int.ModEq.mul``,
``Int.ModEq.pow``, ``Int.ModEq.refl`` and the provided hypotheses at the statement until (a) the
goal is solved or (b) none of these lemmas apply any more.  And that's exactly what we're doing in
our heads when we check the paper statement of the problem.

.. code-block:: lean

   example {a b : ℤ} (ha : a ≡ 2 [ZMOD 4]) :
       a * b ^ 2 + a ^ 2 * b + 3 * a ≡ 2 * b ^ 2 + 2 ^ 2 * b + 3 * 2 [ZMOD 4] := by
     rel [ha]

Example
~~~~~~~

From now on, we will solve more interesting modular arithmetic problems, dealing with steps like
:numref:`Example %s <apply_mod_lemmas_example>` in a single line.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be integers, with :math:`a \equiv 4\mod 5` and
   :math:`b \equiv 3\mod 5`. Show that :math:`ab+b^3+3 \equiv 2\mod 5`.

.. admonition:: Solution

   .. math::

      a b + b ^ 3 + 3  &\equiv 4 b + b ^ 3 + 3  \mod 5\\
      &\equiv 4 \cdot 3 + 3 ^ 3 + 3  \mod 5\\
      &=2+5 \cdot 8\\
      &\equiv 2\mod 5.

.. code-block:: lean

   example {a b : ℤ} (ha : a ≡ 4 [ZMOD 5]) (hb : b ≡ 3 [ZMOD 5]) :
       a * b + b ^ 3 + 3 ≡ 2 [ZMOD 5] :=
     calc
       a * b + b ^ 3 + 3 ≡ 4 * b + b ^ 3 + 3 [ZMOD 5] := by rel [ha]
       _ ≡ 4 * 3 + 3 ^ 3 + 3 [ZMOD 5] := by rel [hb]
       _ = 2 + 5 * 8 := by numbers
       _ ≡ 2 [ZMOD 5] := by extra

Example
~~~~~~~

.. admonition:: Problem

   Show that there exists an integer :math:`a`, such that :math:`6a \equiv 4\mod 11`.

.. admonition:: Solution

   The integer 8 has this property.  Indeed,

   .. math::

      6 \cdot 8 &= 4 + 4 \cdot 11\\
      &\equiv 4\mod 11.

.. code-block:: lean

   example : ∃ a : ℤ, 6 * a ≡ 4 [ZMOD 11] := by
     use 8
     calc
       (6:ℤ) * 8 = 4 + 4 * 11 := by numbers
       _ ≡ 4 [ZMOD 11] := by extra

.. _first_mod_cases:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`x` be an integer.  Show that :math:`x ^ 3 \equiv x\mod 3`.

.. admonition:: Solution

   We consider cases according to the residue of :math:`x` modulo 3.

   **Case 1** (:math:`x\equiv 0\mod 3`):

   .. math::

      x^3 &\equiv 0^3\mod 3\\
      & = 0\\
      &\equiv x\mod 3.

   **Case 2** (:math:`x\equiv 1\mod 3`):

   .. math::

      x^3 &\equiv 1^3\mod 3\\
      & = 1\\
      &\equiv x\mod 3.

   **Case 3** (:math:`x\equiv 2\mod 3`):

   .. math::

      x^3 &\equiv 2^3\mod 3\\
      & = 2 + 3 \cdot 2\\
      &\equiv 2\mod 3\\
      &\equiv x\mod 3.

.. code-block:: lean

   example {x : ℤ} : x ^ 3 ≡ x [ZMOD 3] := by
     mod_cases hx : x % 3
     calc
       x ^ 3 ≡ 0 ^ 3 [ZMOD 3] := by rel [hx]
       _ = 0 := by numbers
       _ ≡ x [ZMOD 3] := by rel [hx]
     calc
       x ^ 3 ≡ 1 ^ 3 [ZMOD 3] := by rel [hx]
       _ = 1 := by numbers
       _ ≡ x [ZMOD 3] := by rel [hx]
     calc
       x ^ 3 ≡ 2 ^ 3 [ZMOD 3] := by rel [hx]
       _ = 2 + 3 * 2 := by numbers
       _ ≡ 2 [ZMOD 3] := by extra
       _ ≡ x [ZMOD 3] := by rel [hx]

Exercises
~~~~~~~~~

1. Let :math:`n` be an integer for which :math:`n\equiv 1\mod 3`.
   Show that :math:`n^3+7n\equiv 2\mod 3`.

   .. code-block:: lean

      example {n : ℤ} (hn : n ≡ 1 [ZMOD 3]) : n ^ 3 + 7 * n ≡ 2 [ZMOD 3] :=
        sorry

2. Let :math:`a` be an integer for which :math:`a\equiv 3\mod 4`.
   Show that :math:`a^3+4a^2+2\equiv 1\mod 4`.

   .. code-block:: lean

      example {a : ℤ} (ha : a ≡ 3 [ZMOD 4]) :
          a ^ 3 + 4 * a ^ 2 + 2 ≡ 1 [ZMOD 4] :=
        sorry

3. Let :math:`a` and :math:`b` be integers.  Show that :math:`(a + b)^3\equiv a^3+b^3\mod 3`.

   .. code-block:: lean

      example (a b : ℤ) : (a + b) ^ 3 ≡ a ^ 3 + b ^ 3 [ZMOD 3] :=
        sorry

4. Show that there exists an integer :math:`a`, such that :math:`4a\equiv 1\mod 7`.

   .. code-block:: lean

      example : ∃ a : ℤ, 4 * a ≡ 1 [ZMOD 7] := by
        sorry

5. Show that there exists an integer :math:`k`, such that :math:`5k\equiv 6\mod 8`.

   .. code-block:: lean

      example : ∃ k : ℤ, 5 * k ≡ 6 [ZMOD 8] := by
        sorry

6. Let :math:`n` be an integer.  Show that :math:`5n^2+3n+7\equiv 1\mod 2`.

   .. code-block:: lean

      example (n : ℤ) : 5 * n ^ 2 + 3 * n + 7 ≡ 1 [ZMOD 2] := by
        sorry

7. Let :math:`x` be an integer.  Show that :math:`x^5\equiv x\mod 5`.

   .. code-block:: lean

      example {x : ℤ} : x ^ 5 ≡ x [ZMOD 5] := by
        sorry
