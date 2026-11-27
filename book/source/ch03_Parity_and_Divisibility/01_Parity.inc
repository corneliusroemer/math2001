.. _parity:

Definitions; parity
-------------------

.. _odd:

Example
~~~~~~~

When a mathematical term is introduced for the first time, it is given a definition.

.. admonition:: Definition

   An integer :math:`a` is *odd*, if there exists an integer :math:`k`, such that :math:`a=2k+1`.

Here's how we make a definition in Lean.

.. code-block:: lean

   def Odd (a : ℤ) : Prop := ∃ k, a = 2 * k + 1

On paper, you need to memorize every definition; this is crucial to be able to work with them.
In Lean, when you see a term whose definition you'd like to double-check, you can right-click
(Windows) / two-finger-click (Mac) to bring up an option "Go to Definition".  This will send you
to the place in the Lean code where the definition was introduced.  (The keyboard shortcut
``Ctrl``-``-`` will bring you back from that definition to where you were working before.)

.. admonition:: Problem

   Show that :math:`7` is odd.

.. admonition:: Solution

   :math:`7=2\cdot 3+1`, so :math:`7` is odd.

Here's how this problem looks in Lean.

.. code-block:: lean

   example : Odd (7:ℤ) := by
     sorry

The goal state at the start is:

.. code-block:: text

   ⊢ Odd 7

You can check a definition within a proof using the ``dsimp`` ("definitional-simplify") tactic.
Here, you can type ``dsimp [Odd]`` within the proof to have the definition of "odd" unfolded for
you:

.. code-block:: lean

   example : Odd (7:ℤ) := by
     dsimp [Odd]

After doing this, the goal is displayed using the definition of "odd" rather than with the word
"odd":

.. code-block:: text

   ⊢ ∃ (k : ℤ), 7 = 2 * k + 1

This is optional, though; the proof will still work if you delete the ``dsimp`` line.

Here is the full Lean translation of the solution.

.. code-block:: lean

   example : Odd (7 : ℤ) := by
     dsimp [Odd]
     use 3
     numbers

If you don't quite follow the proof -- either in its text version or its Lean version -- then
reread some of the examples in :numref:`Section %s <exists>`, such as
:numref:`Example %s <simple_existential>`.

Example
~~~~~~~

Here's a similar example.

.. admonition:: Problem

   Show that :math:`-3` is odd.

.. code-block:: lean

   example : Odd (-3 : ℤ) := by
     sorry

You should show that :math:`-3=2k+1` for some integer :math:`k`.  But what is the :math:`k` that
works?

.. _odd_hyp_goal:

Example
~~~~~~~

.. admonition:: Problem

   Prove that if :math:`n` is an odd integer, then :math:`3n+2` is odd.

.. admonition:: Solution

   Let `n` be odd.  Then there exists an integer :math:`k` such that :math:`n = 2k+1`.  Thus

   .. math::

      3 n + 2 &= 3 (2 k + 1) + 2 \\
      & = 2 (3 k + 2) + 1,

   so :math:`3n+2` is odd.

In the Lean version of the problem, the goal state initially looks like this.

.. code-block:: text

   n : ℤ
   hn : Odd n
   ⊢ Odd (3 * n + 2)

If you want to unfold the definition ``Odd`` in the goal, you can use ``dsimp [Odd]``, as
discussed in :numref:`Example %s <odd>`.  If you want to unfold the definition ``Odd`` everywhere
(goals and hypotheses), you can use ``dsimp [Odd] at *``.  After that the goal state looks like
this:

.. code-block:: text

   n : ℤ
   hn : ∃ (k : ℤ), n = 2 * k + 1
   ⊢ ∃ (k : ℤ), 3 * n + 2 = 2 * k + 1

This is our first encounter with something which might be confusing.  The variable inside an
existential is a "throwaway" variable, which exists only for the duration of the sentence.  So the
same variable might occur within the goal state repeatedly, without meaning the same thing.  Here
the ``k`` in the hypothesis ``hn`` is different from the ``k`` in the goal; it's just the default
name when the definition "odd" is unfolded.

.. code-block:: lean

   example {n : ℤ} (hn : Odd n) : Odd (3 * n + 2) := by
     dsimp [Odd] at *
     obtain ⟨k, hk⟩ := hn
     use 3 * k + 2
     calc
       3 * n + 2 = 3 * (2 * k + 1) + 2 := by rw [hk]
       _ = 2 * (3 * k + 2) + 1 := by ring

Again, you can check that the ``dsimp`` line is not actually needed in the solution.

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be an integer. Prove that if :math:`n` is odd, then :math:`7n-4` is odd.

.. code-block:: lean

   example {n : ℤ} (hn : Odd n) : Odd (7 * n - 4) := by
     sorry

.. _typical_parity:

Example
~~~~~~~

.. admonition:: Problem

   Prove that if the integers :math:`x` and :math:`y` are odd, then :math:`x+y+1` is odd.

.. admonition:: Solution

   Since :math:`x` and :math:`y` are odd, there exists an integer :math:`a` such that
   :math:`x=2a+1`, and there exists an integer :math:`b` such that :math:`y=2b+1`.  Then

   .. math::

      x + y + 1 &= (2 a + 1) + (2 b + 1) + 1 \\
      &= 2  (a + b + 1) + 1,

   so :math:`x+y+1` is odd.

.. code-block:: lean

   example {x y : ℤ} (hx : Odd x) (hy : Odd y) : Odd (x + y + 1) := by
     obtain ⟨a, ha⟩ := hx
     obtain ⟨b, hb⟩ := hy
     use a + b + 1
     calc
       x + y + 1 = 2 * a + 1 + (2 * b + 1) + 1 := by rw [ha, hb]
       _ = 2 * (a + b + 1) + 1 := by ring

Example
~~~~~~~

.. admonition:: Problem

   Prove that if the integers :math:`x` and :math:`y` are odd, then :math:`xy+2y` is odd.

.. admonition:: Solution

   Since :math:`x` and :math:`y` are odd, there exists an integer :math:`a` such that
   :math:`x=2a+1`, and there exists an integer :math:`b` such that :math:`y=2b+1`.  Then

   .. math::

      x y + 2 y &= (2 a + 1)  (2 b + 1) + 2 (2 b + 1) \\
      &= 2  (2 a b + 3 b + a + 1) + 1,

   so :math:`xy+2y` is odd.

.. code-block:: lean

   example {x y : ℤ} (hx : Odd x) (hy : Odd y) : Odd (x * y + 2 * y) := by
     sorry

.. _even:

Example
~~~~~~~

You can probably guess the definition of "even".

.. admonition:: Definition

   An integer :math:`a` is *even*, if there exists an integer :math:`k`, such that :math:`a=2k`.

.. code-block:: lean

   def Even (a : ℤ) : Prop := ∃ k, a = 2 * k

.. admonition:: Problem

   Let :math:`m` be an integer. Prove that if :math:`m` is odd, then :math:`3m-5` is even.

.. admonition:: Solution

   Since `m` is odd, there exists an integer :math:`t` such that :math:`m = 2t+1`.  Thus

   .. math::

      3 m-5 &= 3 (2 t + 1) - 5 \\
      & = 2 (3 t - 1),

   so :math:`3m-5` is even.

.. code-block:: lean

   example {m : ℤ} (hm : Odd m) : Even (3 * m - 5) := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be an even integer. Prove that :math:`n ^ 2 + 2 n - 5` is odd.

.. code-block:: lean

   example {n : ℤ} (hn : Even n) : Odd (n ^ 2 + 2 * n - 5) := by
     sorry

.. _even_or_odd:

Example
~~~~~~~

In fact every integer is either even or odd; we will discuss how to prove this later, in
:numref:`Example %s <even_or_odd_proof>`.

In Lean this fact can be invoked as the lemma ``Int.even_or_odd``:

.. code-block:: lean

   lemma Int.even_or_odd (n : ℤ) : Even n ∨ Odd n :=

.. admonition:: Problem

   Let :math:`n` be an integer. Prove that :math:`n ^ 2 + n + 4` is even.

.. admonition:: Solution

   We consider two cases, depending on whether :math:`n` is even or odd.

   If :math:`n` is even, then there exists an integer :math:`x` such that :math:`n=2x`.  Then

   .. math::

      n ^ 2 + n + 4 &= (2 x) ^ 2 + 2  x + 4\\
      &= 2  (2 x ^ 2 + x + 2),

   so :math:`n ^ 2 + n + 4` is even.

   If :math:`n` is odd, then there exists an integer :math:`x` such that :math:`n=2x+1`.  Then

   .. math::

      n ^ 2 + n + 4 &= (2  x + 1) ^ 2 + (2  x + 1) + 4 \\
      &= 2 (2  x ^ 2 + 3 x + 3),

   so :math:`n ^ 2 + n + 4` is again even.

.. code-block:: lean

   example (n : ℤ) : Even (n ^ 2 + n + 4) := by
     obtain hn | hn := Int.even_or_odd n
     · obtain ⟨x, hx⟩ := hn
       use 2 * x ^ 2 + x + 2
       calc
         n ^ 2 + n + 4 = (2 * x) ^ 2 + 2 * x + 4 := by rw [hx]
         _ = 2 * (2 * x ^ 2 + x + 2) := by ring
     · obtain ⟨x, hx⟩ := hn
       use 2 * x ^ 2 + 3 * x + 3
       calc
         n ^ 2 + n + 4 = (2 * x + 1) ^ 2 + (2 * x + 1) + 4 := by rw [hx]
         _ = 2 * (2 * x ^ 2 + 3 * x + 3) := by ring

Exercises
~~~~~~~~~

1. Prove that -9 is odd.

   .. code-block:: lean

      example : Odd (-9 : ℤ) := by
        sorry

2. Prove that 26 is even.

   .. code-block:: lean

      example : Even (26 : ℤ) := by
        sorry

3. Let :math:`m` be an odd integer and :math:`n` be an even integer.
   Prove that :math:`n + m` is odd.

   .. code-block:: lean

      example {m n : ℤ} (hm : Odd m) (hn : Even n) : Odd (n + m) := by
        sorry

4. Let :math:`p` be an odd integer and let :math:`q` be an even integer.  Show that
   :math:`p - q - 4` is odd.

   .. code-block:: lean

      example {p q : ℤ} (hp : Odd p) (hq : Even q) : Odd (p - q - 4) := by
        sorry

5. Let :math:`a` be an even integer and let :math:`b` be an odd integer.  Show that
   :math:`3a + b - 3` is even.

   .. code-block:: lean

      example {a b : ℤ} (ha : Even a) (hb : Odd b) : Even (3 * a + b - 3) := by
        sorry

6. Prove that if the integers :math:`r` and :math:`s` are odd, then :math:`3r-5s` is even.

   .. code-block:: lean

      example {r s : ℤ} (hr : Odd r) (hs : Odd s) : Even (3 * r - 5 * s) := by
        sorry

7. Let :math:`x` be an integer.  Show that if :math:`x` is odd then so is :math:`x^3`.

   .. code-block:: lean

      example {x : ℤ} (hx : Odd x) : Odd (x ^ 3) := by
        sorry

8. Let :math:`n` be an odd integer.  Show that :math:`n^2-3n+2` is even.

   .. code-block:: lean

      example {n : ℤ} (hn : Odd n) : Even (n ^ 2 - 3 * n + 2) := by
        sorry

9. Let :math:`a` be an integer and suppose that :math:`a` is odd.  Show that :math:`a^2+2a-4` is
   odd.

   .. code-block:: lean

      example {a : ℤ} (ha : Odd a) : Odd (a ^ 2 + 2 * a - 4) := by
        sorry

10. Let :math:`p` be an odd integer.  Show that :math:`p^2+3p-5` is odd.

    .. code-block:: lean

       example {p : ℤ} (hp : Odd p) : Odd (p ^ 2 + 3 * p - 5) := by
         sorry

11. Let :math:`x` and :math:`y` be odd integers.  Show that :math:`xy` is odd.

    .. code-block:: lean

       example {x y : ℤ} (hx : Odd x) (hy : Odd y) : Odd (x * y) := by
         sorry

12. Let :math:`n` be an integer.  Show that :math:`3n^2+3n- 1` is odd.

    .. code-block:: lean

       example (n : ℤ) : Odd (3 * n ^ 2 + 3 * n - 1) := by
         sorry

13. Let :math:`n` be an integer.  Show that there exists an integer :math:`m\geq n` which is odd.

    .. code-block:: lean

       example (n : ℤ) : ∃ m ≥ n, Odd m := by
         sorry

14. Let :math:`a`, :math:`b` and :math:`c` be integers.  Show that at least one of :math:`a-b`,
    :math:`a+c` or :math:`b-c` is even. [#]_

    .. code-block:: lean

       example (a b c : ℤ) : Even (a - b) ∨ Even (a + c) ∨ Even (b - c) := by
         sorry

.. rubric:: Footnotes

.. [#] Exercise taken from Hammack,
   `Book of Proof <https://archive.org/details/book-of-proof-3rd-edition-2018-richard-hammack>`_, Chapter 9.
